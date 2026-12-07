import Introspection.Malleable.CommitRevealChainRedraw
import Introspection.Malleable.Chain.Lemmas

/-! Secrets drawn again, for every cap on the draws.

    `Redraw.deployed (T := N)` draws each secret at most `N + 1` times. The bounds
    below hold for every `N ≥ T` with the numbers of the cap `T`. The real builder
    has no cap. A run of it in which every secret is accepted within `N + 1` draws is
    a run of the cap-`N` builder, so a win in such a run has probability at most the
    cap-`N` advantage; as `N` grows these wins exhaust all wins, so the real builder
    obeys the same bound. That limit step is `Unbounded.advantageReal_redraw_le`
    (`CommitRevealChainReal.lean`), with the law of the real builder taken as the
    supremum over the fuel.

    * `sel_cap`: if the first `T + 1` candidates of each entry do not exhaust it,
      the selection among `N + 1` candidates keeps the same candidates.
    * `advantage_capA_le`: the advantage against the cap `N` is at most the advantage
      against the cap `T` plus the probability that some entry has its first `T + 1`
      candidates refused, under a uniform oracle (`prEvent_key_cap_le`), for any alias.
    * `exhausted_real_le`: that probability is at most
      `∑ i, ρ_i^(T+1) + (E·(T+1))²·c0 + ((T+1)·E'')·((T+1)·E')/M`.
    * `advantage_redraw_capA_le_paper`: the bound of `advantage_redrawA_le_paper` at
      the cap `T`, plus the term of `exhausted_real_le`, for every cap `N ≥ T`.
    * `advantage_redraw_cap_le_paper`: the same without alias openings and without the
      alias term: the case `Alias.none` of `advantage_capA_le` and
      `advantage_redrawA_le_paper_hid` (`aliasHidT_none`), with
      `advantage_deployed_le_deployedA`.

    Proof of `advantage_capA_le`. The seeds of the first `T + 1` of the `N + 1`
    candidates of each entry are a uniform table of the seeds of `T + 1` candidates
    (`prEvent_uniform_comp`, through the injective map `idx i j ↦ idx i (castLE j)`).
    Their commitments are the first `T + 1` columns of the commitments,
    so off exhaustion the two builders return the same key (`sel_cap`), and the
    adversary sees the same input and wins in the same runs.

    Proof of `exhausted_real_le`. `Program.key` turns the oracle into the table
    `tableB` of the ideal game of all candidates (as in `advantage_deployedA_eq`).
    There, when the chain values below the commitments are distinct, the
    commitments are the last chain values (`comOf_tableB`), so exhaustion is
    outside `DLB` (`not_dlb_le`) or exhaustion for `topsB` (`exhausted_le`). -/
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

omit [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [SampleableType R] in
/-- If the first `T + 1` of `N + 1` candidates of each entry do not exhaust it, the
    selection among all `N + 1` keeps the same candidates. `c` is the commitments of
    the first `T + 1` candidates. -/
theorem sel_cap (hTN : T ≤ N) (com : Fin E → Fin (N + 1) → B) (c : Fin E → Fin (T + 1) → B)
    (hc : ∀ i j, c i j = com i (Fin.castLE (Nat.add_le_add_right hTN 1) j))
    (h : ¬ Exhausted Dset c) (i : Fin E) :
    sel Dset com i = Fin.castLE (Nat.add_le_add_right hTN 1) (sel Dset c i) := by
  have hA := accepts_sel Dset c h
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let p : Fin (N + 1) → Bool := fun j =>
      !decide (com i j ∈ Dset) && !decide (∃ i' < i, com i j = com i' (sel Dset com i'))
    have hp : ∀ j : Fin (T + 1), p (Fin.castLE (Nat.add_le_add_right hTN 1) j) = true ↔
        ¬ Rej Dset c (sel Dset c) i j := by
      intro j
      simp only [p, Rej, hc, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        not_or]
      refine and_congr_right fun _ => not_congr (exists_congr fun i' =>
        and_congr_right fun hi' => ?_)
      rw [ih i' hi']
    obtain ⟨j0, hf, hp0, hlt⟩ := find_finRange p ((hp _).mpr (hA.2 i))
    have hs : sel Dset com i = j0 := by rw [sel_eq, hf, Option.getD_some]
    rw [hs]
    rcases lt_trichotomy j0 (Fin.castLE (Nat.add_le_add_right hTN 1) (sel Dset c i)) with
      hl | he | hg
    · have hj : (j0 : ℕ) < (sel Dset c i : ℕ) := by simpa [Fin.lt_def] using hl
      have he : Fin.castLE (Nat.add_le_add_right hTN 1) ⟨j0, hj.trans (sel Dset c i).2⟩ = j0 :=
        Fin.ext rfl
      rw [← he] at hp0
      exact absurd (hA.1 i _ (by simpa [Fin.lt_def] using hj)) ((hp _).mp hp0)
    · exact he
    · exact absurd ((hp _).mpr (hA.2 i)) (by simp [hlt _ hg])

omit [Fintype Y] in
/-- The advantage against the deployed scheme, with the event of the chain scheme. -/
theorem advantage_deployed_form (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    advantage (deployed (T := T) len enc dec Dset aux f allowed adm ht) adv =
      Pr{let H ← $ᵗ (D → Y)
         let x ← bigSecrets (T := T) aux f
         let a ← adv (deployedKey len enc dec Dset H x).2}[
        wins (scheme len enc dec (oneShot aux f) allowed adm ht) H
          (deployedKey len enc dec Dset H x) a] := by
  have hk : ∀ H : D → Y, (deployed (T := T) len enc dec Dset aux f allowed adm ht).keygen H =
      (do let x ← bigSecrets (T := T) aux f; return deployedKey len enc dec Dset H x) :=
    fun _ => rfl
  have hpk : ∀ k : (Fin E → B) × (Fin E → B),
      (deployed (T := T) len enc dec Dset aux f allowed adm ht).pk k = k.2 := fun _ => rfl
  simp only [advantage, experiment, hk, hpk, wins_deployed, prEvent_norm]

omit [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] in
/-- For a fixed oracle `H`, an event of the key of the builder with `N + 1` draws has
    at most the probability for `T + 1` draws, plus that of exhaustion of the first
    `T + 1` candidates: the seeds of these are those of the builder with `T + 1` draws. -/
theorem prEvent_key_cap_le (hTN : T ≤ N) (H : D → Y)
    (W : (Fin E → B) × (Fin E → B) → ProbComp Prop) :
    prEvent (bigSecrets (T := N) aux f >>= fun x => W (deployedKey len enc dec Dset H x)) ≤
      prEvent (bigSecrets (T := T) aux f >>= fun x => W (deployedKey len enc dec Dset H x)) +
        Pr{let x ← bigSecrets (T := T) aux f}[Exhausted Dset (comOf len enc dec H x)] := by
  have hTN' : T + 1 ≤ N + 1 := Nat.add_le_add_right hTN 1
  let ι : Fin (E * (T + 1)) → Fin (E * (N + 1)) := fun k =>
    idx (ent k) (Fin.castLE hTN' (finProdFinEquiv.symm k).2)
  have hι_idx : ∀ i j, ι (idx i j) = idx i (Fin.castLE hTN' j) := fun i j => by
    simp only [ι, ent_idx]
    simp only [idx, Equiv.symm_apply_apply]
  have hι : Function.Injective ι := by
    intro k k' hk
    obtain ⟨i, j, rfl⟩ := exists_idx k
    obtain ⟨i', j', rfl⟩ := exists_idx k'
    rw [hι_idx, hι_idx, idx_inj] at hk
    rw [idx_inj]
    exact ⟨hk.1, Fin.castLE_injective _ hk.2⟩
  have hkey : ∀ (a : A) (r : Fin (E * (N + 1)) → R),
      ¬ Exhausted Dset (comOf len enc dec H fun k => f a (ent k) (r (ι k))) →
      deployedKey len enc dec Dset H (fun k => f a (ent k) (r k)) =
        deployedKey len enc dec Dset H (fun k => f a (ent k) (r (ι k))) := by
    intro a r hX
    have hc : ∀ i j, comOf len enc dec H (fun k => f a (ent k) (r (ι k))) i j =
        comOf len enc dec H (fun k => f a (ent k) (r k)) i (Fin.castLE hTN' j) :=
      fun i j => by simp only [comOf, hι_idx, ent_idx]
    have hp : pick (fun k => f a (ent k) (r k))
          (sel Dset (comOf len enc dec H fun k => f a (ent k) (r k))) =
        pick (fun k => f a (ent k) (r (ι k)))
          (sel Dset (comOf len enc dec H fun k => f a (ent k) (r (ι k)))) := by
      funext i
      simp only [pick, sel_cap Dset hTN _ _ hc hX i, hι_idx, ent_idx]
    simp only [deployedKey, hp]
  simp only [bigSecrets, prEvent_norm]
  refine Lemmas.prEvent_bind_le_add aux _ _ _ fun a => ?_
  rw [← bind_pure_comp, ← prEvent_uniform_comp (V := R) hι,
    ← prEvent_uniform_comp (V := R) hι]
  refine Lemmas.prEvent_bind_le_add _ _ _ _ fun r => ?_
  dsimp only [Function.comp_apply]
  by_cases hX : Exhausted Dset (comOf len enc dec H fun k => f a (ent k) (r (ι k)))
  · exact (prEvent_le_one _).trans (le_add_left (by simp [hX]))
  · rw [hkey a r hX]
    exact le_self_add

/-- Under a uniform oracle, the first `T + 1` candidates of some entry are all refused
    with probability at most `∑ i, ρ_i^(T+1) + (E·(T+1))²·c0 + ((T+1)·E'')·((T+1)·E')/M`. -/
theorem exhausted_real_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b') (F : ℕ)
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0) :
    Pr{let H ← $ᵗ (D → Y); let x ← bigSecrets (T := T) aux f}[
        Exhausted Dset (comOf len enc dec H x)] ≤
      ∑ i : Fin E, rho Y Dset F i ^ (T + 1) + (((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * c0 +
        ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
          Fintype.card Y := by
  -- The ideal game of all candidates, against an adversary that outputs at once.
  have hm : Pr{let H ← $ᵗ (D → Y); let x ← bigSecrets (T := T) aux f}[
        Exhausted Dset (comOf len enc dec H x)] =
      Pr{let w ← bigGame (T := T) (L := L) (t := 0) aux f
          (fun _ => pure (.done Fin.elim0 Fin.elim0)) (inpDep len enc dec Dset)}[
        Exhausted Dset (comOf len enc dec (tableB len enc dec w.1 w.2.1 w.2.2.1) w.1)] := by
    rw [prEvent_bind_map_swap]
    simp only [bigGame, prEvent_norm]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
    have hk := Program.key (lenB len) (encB enc) (decB dec)
      (fun k => hL (ent k)) x (List.finRange _) (List.nodup_finRange _)
      fun H => pure (Exhausted Dset (comOf len enc dec H x))
    simp only [prEvent_norm] at hk
    exact hk
  rw [hm]
  refine (prEvent_mono _ _ (fun w => ¬ DLB len dec w.1 w.2.1 ∨
    Exhausted Dset (topsB len dec w.1 w.2.1)) fun w hw => ?_).trans
      ((prEvent_or_le _ _ _).trans ?_)
  · by_cases hD : DLB len dec w.1 w.2.1
    · rw [comOf_tableB len enc dec hL henc hD] at hw
      exact Or.inr hw
    · exact Or.inl hD
  · calc _ ≤ _ := add_le_add (not_dlb_le len dec aux f hL hinj c0 hguess _ _)
          (exhausted_le len dec Dset aux f hL hlen F hfib _ _)
      _ = _ := by ring

/-! ## With alias openings, then without -/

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
  refine Lemmas.prEvent_bind_le_add _ _ _ _ fun H => ?_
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

/-- `advantage_redraw_le_paper` for every cap `N ≥ T` on the draws of a secret: the bound
    with the numbers of the cap `T`, plus the probability of exhaustion of the first
    `T + 1` candidates (`exhausted_real_le`). A run of the real builder, whose loop stops
    after finitely many draws, is a run of the cap-`N` builder for `N` large enough. The
    step from every cap `N ≥ T` to the real builder is `Unbounded.advantageReal_redraw_le`
    (`CommitRevealChainReal.lean`). Proof: the case `Alias.none` of the alias route
    (`advantage_deployed_le_deployedA`, `advantage_capA_le`, `advantage_redrawA_le_paper_hid`),
    whose alias term is `0` (`aliasHidT_none`). -/
theorem advantage_redraw_cap_le_paper [Fintype B] (hTN : T ≤ N) (hL : ∀ e, len e ≤ L)
    (hlen : ∀ e, 1 ≤ len e) (hLE : L ≤ E) (hL2 : L * L ≤ E)
    (hcoh : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' ∧ dec e k = dec e' k')
    (F : ℕ) (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hfib : ∀ e k c, k < len e → (Finset.univ.filter fun y => dec e k y = c).card ≤ F)
    (hdisj : (∀ e e' j y y', j + 1 < len e' → dec e (len e - 1) y ≠ dec e' j y') ∧
      ∀ x ∈ support (oneShot aux f), ∀ e e' y, dec e (len e - 1) y ≠ x e')
    (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (deployed (T := N) len enc dec Dset aux f allowed adm ht) adv ≤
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
        (∑ i : Fin E, rho Y Dset F i ^ (T + 1) + (((E * (T + 1)) ^ 2 : ℕ) : ℝ≥0∞) * c0 +
          ((((T + 1) * ∑ e, (len e - 1)) * ((T + 1) * ∑ e, len e) : ℕ) : ℝ≥0∞) /
            Fintype.card Y) := by
  have henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b' :=
    fun e k b e' k' b' h => (hcoh e k b e' k' b' h).1
  have h := advantage_redrawA_le_paper_hid (T := T) len enc dec (Alias.none enc dec) Dset aux f
    allowed adm ht hL hlen hLE hL2 hcoh F hinj hfib hdisj (aliasOK_none len enc dec) c0 hguess
    adv Q hQ
  rw [aliasHidT_none, add_zero] at h
  exact (advantage_deployed_le_deployedA (T := N) len enc dec (Alias.none enc dec) Dset aux f
    allowed adm ht adv).trans ((advantage_capA_le len enc dec (Alias.none enc dec) Dset aux f
      allowed adm ht hTN adv).trans
    (add_le_add h (exhausted_real_le len enc dec Dset aux f hL hlen henc F hinj hfib c0 hguess)))

end Redraw

end Introspection.Malleable.Chain
