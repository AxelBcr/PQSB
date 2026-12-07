import Introspection.Malleable.Chain.RedrawSelect
import Introspection.Malleable.Chain.AliasHidden
import Introspection.Malleable.Chain.AliasRestrict
import Introspection.Malleable.CommitRevealChainAlias
import Introspection.Malleable.Chain.RedrawCoincide
import Introspection.Malleable.Chain.RedrawExhaust
import Introspection.Malleable.Chain.RedrawHidden
import Introspection.Malleable.Chain.RedrawRestrict
import Introspection.Malleable.Chain.RedrawMarginal
import Introspection.Script.Prob

/-! Proposition 1 for hash chains with secrets drawn again (the paper's lemma
    `lem:redraw`, appendix `app:redraw`, for PQSB-legacy).

    The builder `Redraw.deployed` draws the secrets one at a time, at most `T + 1`
    times each, under the fixed oracle, and draws a secret again while its
    commitment lies in `Dset` or equals the commitment of an earlier secret
    (`Chain/RedrawBasic.lean`). `Redraw.oneShot` draws each secret once, and
    `advantageDistinct` of the chain scheme with these secrets, a win with
    distinct commitments, is at least the paper's `Adv_1`, which also asks the
    commitments to lie outside `Dset`. Each secret equals a given value with
    probability at most `c0` (`hguess`). Write `M = |Y|`, `E' = ∑ e, len e`,
    `E'' = ∑ e, (len e - 1)` and `ρ_i = (|Dset| + i)·F/M`.

    * `advantage_redraw_le`: for every adversary with at most `Q` queries,

        `advantage ≤ (∏ i, (1 - ρ_i))⁻¹·Adv_1 + (E·(T+1))²·c0
                      + ((T+1)·E'')·((T+1)·E')/M + ∑ i, ρ_i^(T+1)
                      + (Q + t·L)·E·(T+1)·L·(c0 + 1/M)`.
    * `advantage_redraw_le_paper`: the same with `Adv_1` bounded as in
      `advantage_distinct_le_paper`, plus `E²·c0` for secrets drawn once that
      coincide.
    * `advantage_redrawA_le`, `advantage_redrawA_le_paper`: the same for
      `Redraw.deployedA`, whose verification and variants also accept the alias openings
      of `Chain/AliasBasic.lean` (`Chain.schemeA`), plus the term `E·(T+1)·t·c0` (`t`
      openings, `E·(T+1)` candidates). The verification of an alias opening reads one
      point, which the term `(Q + t·L)·...` already counts.

    PQSB-legacy. The entries are the scalars of the four vectors, then the list
    secrets, in the builder's order; a scalar is a chain of length 1 (SHA1), a
    list secret one of length 3 (SHA256, SHA256, RIPEMD160). `aux` is the four
    cell shuffles, `R` the product of the free parts of the cells and 256-bit
    strings, and `f` the DER encoding of the scalar in its cell or the 32 bytes of
    `x_e`, so `c0 = 2^-200`. `Dset` is the 20-byte strings that pass the strict
    DER check. With `T + 1 = 4`, `E = 356`, `t = 16` and the exact count
    `|Dset| = 15465535393190684359103762965463040` (about `2^113.57`, counted outside Lean
    from `script.is_strict_der`), the bound is `(Q+1)·2^-150.5 + 2^-176.8`. Lean proves
    only `|Dset| ≤ 256^17` (`PQSB.card_Dset_le`); for that count `T + 1 = 4` gives no
    useful bound, and `PQSB/AtRest.lean` uses `T + 1 = 8`.

    The real builder has no cap on the draws of a secret. It agrees with this one
    unless some secret is refused `T + 1` times, which has probability at most
    `∑ i, ρ_i^(T+1) + (E·(T+1))²·c0 + (T+1)²·E''·E'/M`, below `2^-176.8` for
    PQSB-legacy with the exact count of `Dset` (`2^-176.87` at 356 entries);
    `Redraw.advantage_redraw_cap_le_paper` (`CommitRevealChainRedrawCap.lean`) proves the
    bound for every cap `N ≥ T`, and `Unbounded.advantageReal_redraw_le`
    (`CommitRevealChainReal.lean`) passes it to the builder without a cap.

    Proof. The file proves the theorems with alias openings first; the plain theorems are
    their case `Alias.none` (no entry has an alias). `Redraw.advantage_deployedA_eq` moves
    the game to the ideal game of all `E·(T+1)` candidates, with uniform links for every
    candidate. A win there falls in one of five cases.
    * Two chain values of the candidates below the commitments coincide
      (`Redraw.not_dlb_le`).
    * Some entry has all its candidates refused (`Redraw.exhausted_le`).
    * The run against the oracle with only the selected chains programmed, or the
      verification of its output, reads a chain point of a candidate that is not
      selected (`Redraw.badT_le`).
    * An alias point of the output is such a chain point (`Redraw.AliasHidT`,
      `Redraw.aliasHidT_le`, `Chain/AliasHidden.lean`).
    * Otherwise the selection `jv` is a run of the builder (`Redraw.accepts_sel`)
      and the win is a win against the selected candidates, with distinct
      commitments (`Redraw.winSelA_of_winFullA`, `Redraw.injSel_of_accepts`). For a
      fixed `jv`, the refused candidates cost `∏ i, ρ_i ^ jv i`
      (`Redraw.rejAll_le`), and the selected candidates are a key drawn once
      (`Redraw.bigGame_pick_eq`, `experiment_eq_ideal`). The sum over `jv` is at most
      `(∏ i, (1 - ρ_i))⁻¹` (`Redraw.sum_prod_pow_le`).
    The commitments decide the selection, and so the adversary's input, only
    through the last links of the candidates when the chain values are distinct
    (`Redraw.inpDep_eq`); `Redraw.bigGame_congr` changes the input on that event.

    `advantage_redrawA_le_hid` and `advantage_redrawA_le_paper_hid` are the two bounds with
    the probability of the fifth case in place of `E·(T+1)·t·c0`. At `Alias.none` that
    probability is `0` (`Redraw.aliasHidT_none`), `schemeA` is `scheme` (`schemeA_none`),
    and the plain builder has at most the advantage of `deployedA`
    (`Redraw.advantage_deployed_le_deployedA`): this gives `advantage_redraw_le` and
    `advantage_redraw_le_paper` with their own right sides. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

variable {A R B D Y : Type} {E T t L : ℕ}
  [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (al : Alias E B D Y) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The core of `advantage_redrawA_le`, for any alias: the bound with the probability of
    `AliasHidT` in place of its bound `E·(T+1)·t·c0`. At `Alias.none` that probability is
    `0` (`aliasHidT_none`), which gives the plain `advantage_redraw_le`. -/
theorem advantage_redrawA_le_hid (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (F : ℕ)
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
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
        Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
          AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] := by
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
      Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
        AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] :=
    calc _ = Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
          DLB len dec w.1 w.2.1 ∧
            AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] :=
          bigGame_congr aux f adv _ _ (fun x ℓ _ => DLB len dec x ℓ)
            (fun _ _ _ hD => inpDep_eq len enc dec Dset hL henc hD)
            (fun x ℓ g a => AliasHidT len enc dec al Dset aux f allowed adm ht x ℓ g a)
      _ ≤ _ := prEvent_mono _ _ _ fun _ h => h.2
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
            (Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
                AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] +
              (∏ i : Fin E, (1 - rho Y Dset F i))⁻¹ *
                advantageDistinct (schemeA len enc dec al (oneShot aux f) allowed adm ht) adv))) :=
        add_le_add (not_dlb_le len dec aux f hL hinj c0 hguess adv _)
          (add_le_add (exhausted_le len dec Dset aux f hL hlen F hfib adv _)
            (add_le_add hbad (add_le_add hbadA hgood)))
    _ = _ := by ring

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
        ((E * (T + 1) * t : ℕ) : ℝ≥0∞) * c0 :=
  (advantage_redrawA_le_hid (T := T) len enc dec al Dset aux f allowed adm ht hL hlen henc F hinj
    hfib c0 hguess adv Q hQ).trans (add_le_add le_rfl
      (aliasHidT_le len enc dec al Dset aux f allowed adm ht hL hlen henc hal c0 hguess adv))

/-! ## The bound in the form of the paper -/

omit [DecidableEq B] in
/-- A secret of a key drawn once equals a given value with probability at most `c0`
    given the others: for fixed auxiliary choices its seed is independent of the others. -/
theorem guessBound_oneShot [Fintype B] (c0 : ℝ≥0∞)
    (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0) :
    CommitReveal.GuessBound (oneShot aux f) c0 := by
  intro e g
  simp only [oneShot, prEvent_norm]
  refine Script.prEvent_bind_le_const_mul _ _ _ _ fun a _ => ?_
  rw [← bind_pure_comp, Program.resample_fin e]
  have hiff : ∀ u (r : Fin E → R), ((fun i => f a i (Function.update r e u i)) = g) ↔
      (f a e u = g e ∧ ∀ e', e' ≠ e → f a e' (r e') = g e') := by
    intro u r
    constructor
    · intro h
      refine ⟨by simpa using congrFun h e, fun e' he' => ?_⟩
      simpa [he'] using congrFun h e'
    · rintro ⟨hu, hr⟩
      funext i
      by_cases hi : i = e
      · subst hi; simpa using hu
      · simpa [hi] using hr i hi
  have h2 := prEvent_bind_bind_and ($ᵗ R) ($ᵗ (Fin E → R)) (fun u => f a e u = g e)
    fun r => ∀ e', e' ≠ e → f a e' (r e') = g e'
  simp only [hiff, prEvent_norm]
  rw [h2]
  exact mul_le_mul' (hguess a e (g e)) le_rfl

omit [DecidableEq B] in
/-- Two secrets of a key drawn once coincide with probability at most `E²·c0`. -/
theorem oneShot_not_injective_le (c0 : ℝ≥0∞)
    (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0) :
    Pr{let x ← oneShot aux f}[¬ Function.Injective x] ≤ ((E * E : ℕ) : ℝ≥0∞) * c0 := by
  classical
  have hpair : ∀ {k k' : Fin E}, k ≠ k' → Pr{let x ← oneShot aux f}[x k = x k'] ≤ c0 := by
    intro k k' hne
    simp only [oneShot, prEvent_norm]
    refine CommitReveal.prEvent_bind_le _ _ fun a _ => ?_
    rw [← bind_pure_comp, Program.resample_fin k]
    simp only [Function.update_self, Function.update_of_ne hne.symm]
    rw [prEvent_bind_bind_swap]
    refine CommitReveal.prEvent_bind_le _ _ fun r _ => ?_
    simpa only [prEvent_norm] using hguess a k (f a k' (r k'))
  refine (prEvent_mono _ _ (fun x => ∃ p ∈ (Finset.univ : Finset (Fin E × Fin E)),
    p.1 ≠ p.2 ∧ x p.1 = x p.2) fun x hx => ?_).trans ?_
  · simp only [Function.Injective, not_forall] at hx
    obtain ⟨k, k', h, hne⟩ := hx
    exact ⟨(k, k'), Finset.mem_univ _, hne, h⟩
  refine (prEvent_exists_finset_le_card_mul (ε := c0) _ _
    (fun (p : Fin E × Fin E) (x : Fin E → B) => p.1 ≠ p.2 ∧ x p.1 = x p.2)
      fun p _ => ?_).trans (le_of_eq ?_)
  · by_cases hp : p.1 = p.2
    · simp [hp]
    · exact (prEvent_mono _ _ _ fun x hx => hx.2).trans (hpair hp)
  · simp

/-- The core of `advantage_redrawA_le_paper`, for any alias: `advantage_redrawA_le_hid` with
    `Adv_1` bounded as in `advantage_distinctA_le_paper`, for chains with at least one link,
    `L ≤ E` and `L² ≤ E`; the secrets drawn once coincide with probability at most `E²·c0`
    (`oneShot_not_injective_le`). The `_paper` and `_cap_` forms, with and without alias
    openings, all go through it. -/
theorem advantage_redrawA_le_paper_hid [Fintype B] (hL : ∀ e, len e ≤ L)
    (hlen : ∀ e, 1 ≤ len e)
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
        Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
          AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] := by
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
  refine (advantage_redrawA_le_hid len enc dec al Dset aux f allowed adm ht hL hlen henc F hinj
    hfib c0 hguess adv Q hQ).trans ?_
  exact add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul' le_rfl hAD) le_rfl) le_rfl)
    le_rfl) le_rfl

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
  have henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' :=
    fun e k b e' k' b' h => (hcoh e k b e' k' b' h).1
  exact (advantage_redrawA_le_paper_hid (T := T) len enc dec al Dset aux f allowed adm ht hL hlen
    hLE hL2 hcoh F hinj hfib hdisj hal c0 hguess adv Q hQ).trans (add_le_add le_rfl
      (aliasHidT_le len enc dec al Dset aux f allowed adm ht hL hlen henc hal c0 hguess adv))

/-! ## Without alias openings -/

/-- Proposition 1 for hash chains against the PQSB-legacy builder, which draws a
    secret again while its commitment lies in `Dset` or repeats an earlier one, at
    most `T + 1` draws per secret. Proof: the case `Alias.none` of
    `advantage_redrawA_le_hid`, whose alias term is `0` (`aliasHidT_none`), with
    `advantage_deployed_le_deployedA` and `schemeA_none`. -/
theorem advantage_redraw_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (F : ℕ)
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (deployed (T := T) len enc dec Dset aux f allowed adm ht) adv ≤
      (∏ i : Fin E, (1 - rho Y Dset F i))⁻¹ *
          advantageDistinct (scheme len enc dec (oneShot aux f) allowed adm ht) adv +
        ((((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * c0 +
          ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
            Fintype.card Y) +
        ∑ i : Fin E, rho Y Dset F i ^ (T + 1) +
        ((Q + t * L : ℕ) : ℝ≥0∞) * ((E * (T + 1) * L : ℕ) : ℝ≥0∞) *
          (c0 + (Fintype.card Y : ℝ≥0∞)⁻¹) := by
  have h := advantage_redrawA_le_hid (T := T) len enc dec (Alias.none enc dec) Dset aux f allowed
    adm ht hL hlen henc F hinj hfib c0 hguess adv Q hQ
  rw [aliasHidT_none, add_zero, schemeA_none] at h
  exact (advantage_deployed_le_deployedA len enc dec (Alias.none enc dec) Dset aux f allowed adm
    ht adv).trans h

/-- `advantage_redraw_le` with `Adv_1` bounded as in `advantage_distinct_le_paper`, for
    chains with at least one link, `L ≤ E` and `L² ≤ E`; the secrets drawn once
    coincide with probability at most `E²·c0` (`oneShot_not_injective_le`). Proof: the
    case `Alias.none` of `advantage_redrawA_le_paper_hid`, whose alias term is `0`
    (`aliasHidT_none`), with `advantage_deployed_le_deployedA`. -/
theorem advantage_redraw_le_paper [Fintype B] (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hLE : L ≤ E) (hL2 : L * L ≤ E)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ x ∈ support (oneShot aux f), ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (deployed (T := T) len enc dec Dset aux f allowed adm ht) adv ≤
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
          (c0 + (Fintype.card Y : ℝ≥0∞)⁻¹) := by
  have h := advantage_redrawA_le_paper_hid (T := T) len enc dec (Alias.none enc dec) Dset aux f
    allowed adm ht hL hlen hLE hL2 hcoh F hinj hfib hdisj (aliasOK_none len enc dec) c0 hguess
    adv Q hQ
  rw [aliasHidT_none, add_zero] at h
  exact (advantage_deployed_le_deployedA len enc dec (Alias.none enc dec) Dset aux f allowed adm
    ht adv).trans h

end Redraw

end Introspection.Malleable.Chain
