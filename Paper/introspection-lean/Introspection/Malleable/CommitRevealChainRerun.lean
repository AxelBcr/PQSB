import Introspection.Malleable.Chain.RerunMulRetry
import Introspection.Malleable.Chain.RerunMulIdeal
import Introspection.Malleable.Chain.RerunMulCoincide
import Introspection.Malleable.Chain.RerunMulProduct
import Introspection.Malleable.Chain.RerunMulHidden
import Introspection.Malleable.Chain.RerunMulRestrict
import Introspection.Malleable.Chain.RerunMulMarginal

/-! Proposition 1 for hash chains when the whole key builder is run again, with a
    factor instead of an added term (PQSB-segwit).

    The PQSB-segwit builder refuses a key with two equal commitments and the user
    runs it again under the same hash functions: `Scheme.withRetry` with
    `acc p = decide (Function.Injective p)`, at most `N + 1` runs, the last key kept
    even if it is refused (`Retry.lean`). `Chain.advantage_rerun_le` (additive form, kept in
    `Legacy/RerunAdditive.lean`) bounds the advantage by `advantageDistinct` plus the
    probability that one run is refused;
    here that term becomes a factor. Each run draws the whole key `secrets`, with
    guessing probability at most `ε` for each secret given the others (`hε`). Write
    `M = |Y|`, `E' = ∑ e, len e`, `E'' = ∑ e, (len e - 1)` and
    `ρ = rhoRound Y E F = (E·(E-1)/2)·F/M`, the probability that one run is refused
    on the last links of its chains.

    * `RerunMul.advantage_rerun_le_mul`: for every cap `T ≤ N` and every adversary
      with at most `Q` queries,

        `advantage ≤ (1 - ρ)⁻¹·advantageDistinct + (E·(T+1))²·ε
                      + ((T+1)·E'')·((T+1)·E')/M + ρ^(T+1)
                      + (Q + t·L)·E·(T+1)·L·(ε + 1/M)`.

    * `RerunMul.advantage_rerun_le_mul_paper`: the same with `advantageDistinct`
      bounded as in `advantage_distinct_le_paper`.

    PQSB-segwit. `F/M = 2^-160` and `E ≤ 110` give `ρ ≤ 2^-147.4`, so the factor is
    `(1 - ρ)⁻¹ < 1 + 2^-146`, and with `T = 1` the term `ρ^(T+1)` is below `2^-294`;
    the bound with `T = 1` holds for every cap `N ≥ 1` on the runs.

    Proof. `RerunMul.advantage_withRetry_cap` replaces the builder with `N + 1` runs by
    the one with `T + 1` runs, counting a refused key as a win, and
    `RerunMul.experiment_withRetry_eq` moves that game to the ideal game of all
    `T + 1` rounds, with uniform links for every round (`RerunMul.allGame`). A win
    with an accepted key, or a refused key, falls in one of four cases.
    * Two chain values below the commitments coincide (`RerunMul.rounds_not_dlb_le`).
    * Every round is refused on its last links (`RerunMul.allRefused_le`).
    * The run against the oracle with only the kept round programmed, or the
      verification of its output, reads a chain point of another round
      (`RerunMul.badRun_le`).
    * Otherwise the kept round `k` is the first accepted one
      (`RerunMul.selRound_spec`), the key is accepted
      (`RerunMul.accRun_of_not_allRefused`), and the win is a win against round `k`
      with distinct commitments (`RerunMul.winRound_of_winRun`,
      `RerunMul.injSel_of_tops`). The refused rounds before `k` cost `ρ^k`
      (`RerunMul.refused_le`), round `k` is a key drawn once
      (`RerunMul.allGame_pick_eq`, `experiment_eq_ideal`), and
      `∑ k, ρ^k ≤ (1 - ρ)⁻¹` (`RerunMul.sum_pow_le`).
    The commitments decide the kept round, and so the adversary's input, only through
    the last links when the chain values are distinct (`RerunMul.inpRun_eq`);
    `RerunMul.allGame_congr` changes the input on that event. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace RerunMul
open Redraw

variable {B D Y : Type} {E t L : ℕ}
  [Fintype B] [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- Proposition 1 for hash chains against the PQSB-segwit builder, which refuses a key
    with two equal commitments and is run again, at most `N + 1` times, under the same
    oracle: a factor `(1 - ρ)⁻¹` on the advantage with distinct commitments, and added
    terms at any cap `T ≤ N`. -/
theorem advantage_rerun_le_mul (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (F : ℕ)
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε) {T N : ℕ} (hTN : T ≤ N)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage ((scheme len enc dec secrets allowed adm ht).withRetry
        (fun p => decide (Function.Injective p)) N) adv ≤
      (1 - rhoRound Y E F)⁻¹ * advantageDistinct (scheme len enc dec secrets allowed adm ht) adv +
        ((((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * ε +
          ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
            Fintype.card Y) +
        rhoRound Y E F ^ (T + 1) +
        ((Q + t * L : ℕ) : ℝ≥0∞) * ((E * (T + 1) * L : ℕ) : ℝ≥0∞) *
          (ε + (Fintype.card Y : ℝ≥0∞)⁻¹) := by
  -- The cap `T`, then the ideal game of all rounds.
  have hcap := advantage_withRetry_cap (scheme len enc dec secrets allowed adm ht)
    (fun p => decide (Function.Injective p)) hTN adv
  have hideal := experiment_withRetry_eq len enc dec secrets allowed adm ht (T := T) hL adv
    fun H k a => (wins (scheme len enc dec secrets allowed adm ht) H k a ∧
        decide (Function.Injective ((scheme len enc dec secrets allowed adm ht).pk k)) = true) ∨
      decide (Function.Injective ((scheme len enc dec secrets allowed adm ht).pk k)) = false
  refine (hcap.trans_eq hideal).trans ?_
  -- The four cases of a win with an accepted key, or of a refused key.
  refine (prEvent_mono _ _ (fun w => ¬ DLB len dec w.1 w.2.1 ∨
      (AllRefused len dec w.1 w.2.1 ∨
        ((DLB len dec w.1 w.2.1 ∧
            BadRun len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2) ∨
          (DLB len dec w.1 w.2.1 ∧ (¬ AllRefused len dec w.1 w.2.1 ∧
            ¬ BadRun len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
            WinRun len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)))))
      fun w hw => ?_).trans
      ((prEvent_or_le _ _ _).trans (add_le_add le_rfl ((prEvent_or_le _ _ _).trans
        (add_le_add le_rfl (prEvent_or_le _ _ _))))) |>.trans ?_
  · by_cases hD : DLB len dec w.1 w.2.1
    · by_cases hX : AllRefused len dec w.1 w.2.1
      · exact Or.inr (Or.inl hX)
      · by_cases hB : BadRun len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2
        · exact Or.inr (Or.inr (Or.inl ⟨hD, hB⟩))
        · have hA := accRun_of_not_allRefused len enc dec (g := w.2.2.1) hL henc hD hX
          refine Or.inr (Or.inr (Or.inr ⟨hD, hX, hB, ?_⟩))
          rcases hw with ⟨hw, _⟩ | hw
          · exact hw
          · have hn := of_decide_eq_false hw
            exact absurd hA hn
    · exact Or.inl hD
  -- A read of a chain point of another round.
  have hbad : Pr{let w ← allGame (T := T) (L := L) secrets adv (inpRun len enc dec)}[
        DLB len dec w.1 w.2.1 ∧
          BadRun len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      ((Q + t * L : ℕ) : ℝ≥0∞) * ((E * (T + 1) * L : ℕ) : ℝ≥0∞) *
        (ε + (Fintype.card Y : ℝ≥0∞)⁻¹) :=
    calc _ = Pr{let w ← allGame (T := T) (L := L) secrets adv (inpRound len enc dec)}[
          DLB len dec w.1 w.2.1 ∧
            BadRun len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] :=
          allGame_congr secrets adv _ _ (fun x ℓ _ => DLB len dec x ℓ)
            (fun _ _ _ hD => inpRun_eq len enc dec hL henc hD)
            (fun x ℓ g a => BadRun len enc dec secrets allowed adm ht x ℓ g a)
      _ ≤ Pr{let w ← allGame (T := T) (L := L) secrets adv (inpRound len enc dec)}[
          BadRun len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] :=
          prEvent_mono _ _ _ fun _ h => h.2
      _ ≤ _ := badRun_le len enc dec secrets allowed adm ht hL hlen henc hinj ε hε adv Q hQ
  -- A fixed kept round: the refused rounds before it, then a key drawn once.
  have hAD : advantageDistinct (scheme len enc dec secrets allowed adm ht) adv =
      Pr{let w ← idealGame (L := L) len enc dec secrets adv}[
        WinOnce len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] :=
    experiment_eq_ideal len enc dec secrets allowed adm ht hL adv
      fun H k a => wins (scheme len enc dec secrets allowed adm ht) H k a ∧
        Function.Injective k.2
  have hk : ∀ k : Fin (T + 1),
      Pr{let w ← allGame (T := T) (L := L) secrets adv (inpRound len enc dec)}[
        selRound (topsB len dec w.1 w.2.1) = k ∧
          (RefusedBefore len dec w.1 w.2.1 k ∧
            (WinRound len enc dec secrets allowed adm ht (fun _ => k) w.1 w.2.1 w.2.2.1
                w.2.2.2 ∧
              InjSel len enc dec (fun _ => k) w.1 w.2.1 w.2.2.1))] ≤
        rhoRound Y E F ^ (k : ℕ) *
          advantageDistinct (scheme len enc dec secrets allowed adm ht) adv := by
    intro k
    calc _ = Pr{let w ← allGame (L := L) secrets adv (inpSel len enc dec fun _ => k)}[
          selRound (topsB len dec w.1 w.2.1) = k ∧
            (RefusedBefore len dec w.1 w.2.1 k ∧
              (WinRound len enc dec secrets allowed adm ht (fun _ => k) w.1 w.2.1 w.2.2.1
                  w.2.2.2 ∧
                InjSel len enc dec (fun _ => k) w.1 w.2.1 w.2.2.1))] :=
          allGame_congr secrets adv _ _ (fun x ℓ _ => selRound (topsB len dec x ℓ) = k)
            (fun x ℓ g h => by simp only [inpRound, h])
            (fun x ℓ g a => RefusedBefore len dec x ℓ k ∧
              (WinRound len enc dec secrets allowed adm ht (fun _ => k) x ℓ g a ∧
                InjSel len enc dec (fun _ => k) x ℓ g))
      _ ≤ Pr{let w ← allGame (L := L) secrets adv (inpSel len enc dec fun _ => k)}[
          RefusedBefore len dec w.1 w.2.1 k ∧
            WinOnce len enc dec secrets allowed adm ht (pick w.1 fun _ => k)
              (pick w.2.1 fun _ => k) w.2.2.1 w.2.2.2] :=
          prEvent_mono _ _ _ fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      _ ≤ rhoRound Y E F ^ (k : ℕ) *
          Pr{let w ← allGame (L := L) secrets adv (inpSel len enc dec fun _ => k)}[
            WinOnce len enc dec secrets allowed adm ht (pick w.1 fun _ => k)
              (pick w.2.1 fun _ => k) w.2.2.1 w.2.2.2] :=
          refused_le len enc dec secrets hL hlen F hfib adv k
            (WinOnce len enc dec secrets allowed adm ht)
      _ = _ := by
          rw [allGame_pick_eq len enc dec secrets adv k
            (WinOnce len enc dec secrets allowed adm ht), hAD]
  have hgood : Pr{let w ← allGame (T := T) (L := L) secrets adv (inpRun len enc dec)}[
        DLB len dec w.1 w.2.1 ∧ (¬ AllRefused len dec w.1 w.2.1 ∧
          ¬ BadRun len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
          WinRun len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)] ≤
      (1 - rhoRound Y E F)⁻¹ * advantageDistinct (scheme len enc dec secrets allowed adm ht) adv :=
    calc _ = Pr{let w ← allGame (T := T) (L := L) secrets adv (inpRound len enc dec)}[
          DLB len dec w.1 w.2.1 ∧ (¬ AllRefused len dec w.1 w.2.1 ∧
            ¬ BadRun len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
            WinRun len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2)] :=
          allGame_congr secrets adv _ _ (fun x ℓ _ => DLB len dec x ℓ)
            (fun _ _ _ hD => inpRun_eq len enc dec hL henc hD)
            (fun x ℓ g a => ¬ AllRefused len dec x ℓ ∧
              ¬ BadRun len enc dec secrets allowed adm ht x ℓ g a ∧
              WinRun len enc dec secrets allowed adm ht x ℓ g a)
      _ ≤ Pr{let w ← allGame (T := T) (L := L) secrets adv (inpRound len enc dec)}[
          ∃ k, selRound (topsB len dec w.1 w.2.1) = k ∧
            (RefusedBefore len dec w.1 w.2.1 k ∧
              (WinRound len enc dec secrets allowed adm ht (fun _ => k) w.1 w.2.1 w.2.2.1
                  w.2.2.2 ∧
                InjSel len enc dec (fun _ => k) w.1 w.2.1 w.2.2.1))] := by
          refine prEvent_mono _ _ _ fun w h => ?_
          obtain ⟨hD, hX, hB, hw⟩ := h
          have hex : ∃ j, Function.Injective fun i => topsB len dec w.1 w.2.1 i j := by
            by_contra hc
            exact hX fun j hj => hc ⟨j, hj⟩
          obtain ⟨hsel, hbefore⟩ := selRound_spec _ hex
          exact ⟨_, rfl, hbefore,
            winRound_of_winRun len enc dec secrets allowed adm ht hL henc hD hB hw,
            injSel_of_tops len enc dec hL henc hD hsel⟩
      _ ≤ ∑ k : Fin (T + 1),
          Pr{let w ← allGame (T := T) (L := L) secrets adv (inpRound len enc dec)}[
            selRound (topsB len dec w.1 w.2.1) = k ∧
              (RefusedBefore len dec w.1 w.2.1 k ∧
                (WinRound len enc dec secrets allowed adm ht (fun _ => k) w.1 w.2.1 w.2.2.1
                    w.2.2.2 ∧
                  InjSel len enc dec (fun _ => k) w.1 w.2.1 w.2.2.1))] :=
          prEvent_exists_le _ _
      _ ≤ ∑ k : Fin (T + 1), rhoRound Y E F ^ (k : ℕ) *
          advantageDistinct (scheme len enc dec secrets allowed adm ht) adv :=
          Finset.sum_le_sum fun k _ => hk k
      _ = (∑ k : Fin (T + 1), rhoRound Y E F ^ (k : ℕ)) *
          advantageDistinct (scheme len enc dec secrets allowed adm ht) adv :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_left (sum_pow_le _) _
  calc _ ≤ ((((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * ε +
          ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
            Fintype.card Y) +
        (rhoRound Y E F ^ (T + 1) +
          (((Q + t * L : ℕ) : ℝ≥0∞) * ((E * (T + 1) * L : ℕ) : ℝ≥0∞) *
              (ε + (Fintype.card Y : ℝ≥0∞)⁻¹) +
            (1 - rhoRound Y E F)⁻¹ *
              advantageDistinct (scheme len enc dec secrets allowed adm ht) adv)) :=
        add_le_add (rounds_not_dlb_le len dec secrets hL hinj ε hε adv _)
          (add_le_add (allRefused_le len dec secrets hL hlen F hfib adv _)
            (add_le_add hbad hgood))
    _ = _ := by ring

/-- `advantage_rerun_le_mul` with the bound of `advantage_distinct_le_paper`, for
    distinct secrets, chains with at least one link, `L ≤ E` and `L² ≤ E`. -/
theorem advantage_rerun_le_mul_paper (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (hLE : L ≤ E) (hL2 : L * L ≤ E)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ x ∈ support secrets, ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (hinjx : ∀ x ∈ support secrets, Function.Injective x) {T N : ℕ} (hTN : T ≤ N)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage ((scheme len enc dec secrets allowed adm ht).withRetry
        (fun p => decide (Function.Injective p)) N) adv ≤
      (1 - rhoRound Y E F)⁻¹ *
          (((Q + 1 : ℕ) : ℝ≥0∞) * (E : ℝ≥0∞) * (2 * (F : ℝ≥0∞) / Fintype.card Y + ε) +
            ((Q + 1 : ℕ) : ℝ≥0∞) * (((∑ e, (len e - 1)) * (∑ e, len e + 2) : ℕ) : ℝ≥0∞) /
              Fintype.card Y) +
        ((((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * ε +
          ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
            Fintype.card Y) +
        rhoRound Y E F ^ (T + 1) +
        ((Q + t * L : ℕ) : ℝ≥0∞) * ((E * (T + 1) * L : ℕ) : ℝ≥0∞) *
          (ε + (Fintype.card Y : ℝ≥0∞)⁻¹) := by
  have henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' :=
    fun e k b e' k' b' h => (hcoh e k b e' k' b' h).1
  refine (advantage_rerun_le_mul len enc dec secrets allowed adm ht hL hlen henc F hinj hfib ε
    hε hTN adv Q hQ).trans ?_
  exact add_le_add (add_le_add (add_le_add (mul_le_mul' le_rfl
    (advantage_distinct_le_paper len enc dec secrets allowed adm ht hL hlen hLE hL2 hcoh F hinj
      hfib hdisj ε hε hinjx adv Q hQ)) le_rfl) le_rfl) le_rfl

end RerunMul

end Introspection.Malleable.Chain
