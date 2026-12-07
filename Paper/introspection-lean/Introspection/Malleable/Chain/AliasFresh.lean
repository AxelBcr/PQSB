import Introspection.Malleable.Chain.AliasBasic

/-! Hash chains with alias openings: the verification of the decisive opening.

    The deterministic half of `verHit_le` (`Chain/Fresh.lean`) for decisive components at
    the depth of the commitment too. Fix `x`, `ℓ` with `Distinct len dec x ℓ`.

    * `finVA_budget`: the program `finVA` makes at most `L` reads (the walk of a
      regular opening makes `len e - d ≤ L`, an alias opening one read, `1 ≤ len e ≤ L`).
    * `followsA_iff`: `follows_iff` for depths up to the chain length, the depth of the
      commitment included (the proof of `follows_iff` only uses `n.2 ≤ len n.1`).
    * `decPA_eq`, `decRobA_of_decSel`: `decP_eq`, `decRob_of_decSel` with `OkDepth` in
      place of `d < len e`: `decPA` finds the decisive component whenever it has an
      admissible depth. A component before it is skipped by `decPA` only if its depth is
      not admissible, and then the predicate is false, as for `decP`.
    * `verHitA_mem_log`: a hit, `VerHit` or `AliasVerHit`, is a bad cell (`badVA`) in the log
      of the replay followed by `finVA`. For `VerHit` this is `verHit_mem_log` with
      `decPA` (the branch `d < len e` of `finVA`, `mem_verify`). For `AliasVerHit` the
      cell is the alias point `q`: `finVA` evaluates it by `step` (`q` is not programmed,
      so `lookup q = none` and the log contains `⟨q, g q⟩`), it is not queried by the
      run, not programmed, and `dec e (len e - 1) (g q) = al.dec e (g q)` (`hal.dec_last`)
      is `chainVal e (len e - 1 + 1) = chainVal e (len e)`; take `k = len e - 1`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Fresh

section aliasFresh
variable {B D Y : Type} {E t L : ℕ} [DecidableEq D] (len : Fin E → ℕ)
  (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (al : Alias E B D Y)
  (x : Fin E → B) (ℓ : Fin E → Fin L → Y)

/-- The program `finVA` makes at most `L` reads. -/
theorem finVA_budget (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (n : Fin t → Sel E) (s : Fin t → B) (τ : Requests (Sel E) B t) :
    IsTotalQueryBound (finVA len enc dec al x ℓ n s τ) L := by
  unfold finVA
  split
  · rename_i i _
    split_ifs
    · exact (isTotalQueryBound_verify len enc dec x ℓ _ _ _ _).mono
        ((Nat.sub_le _ _).trans (hL _))
    · exact (isTotalQueryBound_step len enc dec x ℓ (al.enc (n i).1 (s i))
        (fun _ => (pure () : OracleComp (CommitReveal.Spec D Y) Unit)) 0 fun _ => trivial).mono
        (by have := hlen (n i).1; have := hL (n i).1; omega)
  · trivial

variable [DecidableEq B] (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (secrets : ProbComp (Fin E → B)) (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

section hyp
variable (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
  (hD : Distinct len dec x ℓ) (hL : ∀ e, len e ≤ L)
include henc hD hL

omit [DecidableEq B] in
/-- `follows_iff` for depths up to the chain length, the commitment included. -/
theorem followsA_iff (g : D → Y) {τ : Requests (Sel E) B t} (hτ : GoodReplies len dec x ℓ τ)
    {n : Sel E} (hn : n.2 ≤ len n.1) {y : B} :
    Follows enc dec (table len enc dec x ℓ g) τ n y ↔ FollowsC dec x ℓ τ n y := by
  unfold Follows FollowsC
  refine exists_congr fun i => exists_congr fun d' => exists_congr fun r =>
    and_congr_right fun hi => and_congr_right fun hd => ?_
  have hr : r = chainVal dec x ℓ n.1 (min d' (len n.1)) := hτ i _ r hi
  rw [Nat.min_eq_left (by omega)] at hr
  have key : walk enc dec (table len enc dec x ℓ g) n.1 d' (n.2 - d') r =
      chainVal dec x ℓ n.1 n.2 := by
    rw [hr, walk_table len dec henc hD.low hL g (by omega : d' + (n.2 - d') ≤ len n.1),
      Nat.add_sub_of_le hd]
  rw [key]

omit [DecidableEq B] in
/-- If the decisive component of the run has an admissible depth, `decPA` finds it. -/
theorem decPA_eq (g : D → Y) {τ : Requests (Sel E) B t} (hτ : GoodReplies len dec x ℓ τ)
    {n : Fin t → Sel E} {s : Fin t → B} {i : Fin t}
    (hi : decisive enc dec (table len enc dec x ℓ g) n s τ = some i)
    (hd : OkDepth len al (n i)) :
    decPA len dec al x ℓ n s τ = some i := by
  classical
  unfold decisive at hi
  unfold decPA
  rw [List.find?_eq_some_iff_append] at hi ⊢
  obtain ⟨hpi, as, bs, hl, has⟩ := hi
  refine ⟨?_, as, bs, hl, fun a ha => ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hpi
    exact ⟨hd, fun hF => hpi ((followsA_iff len enc dec x ℓ henc hD hL g hτ hd.le_len).mpr hF)⟩
  · have hF := has a ha
    simp only [Bool.not_not, decide_eq_true_eq] at hF
    by_cases hv : OkDepth len al (n a)
    · have := (followsA_iff len enc dec x ℓ henc hD hL g hτ hv.le_len).mp hF
      simp [hv, this]
    · simp [hv]

/-- The robust decisive component is the decisive one when that has an admissible depth. -/
theorem decRobA_of_decSel (g : D → Y) (a : Tree D Y (Sel E) B t) {e : Fin E} {d : ℕ} {s : B}
    (hdec : decSel len enc dec secrets allowed adm ht x ℓ g a = some ((e, d), s))
    (hd : OkDepth len al (e, d)) :
    decRobA len enc dec al x ℓ allowed secrets adm ht g a = some ((e, d), s) := by
  unfold decSel at hdec
  unfold decRobA
  rcases ho : outcome len enc dec secrets allowed adm ht x ℓ g a with _ | ⟨n, sA, τ'⟩
  · simp [ho] at hdec
  · simp only [ho, Option.map_eq_some_iff] at hdec ⊢
    obtain ⟨i, hi, hi'⟩ := hdec
    have hτ' : GoodReplies len dec x ℓ τ' :=
      goodReplies_of_run len enc dec x ℓ allowed secrets adm ht henc hD hL g rfl a
        Requests.empty (goodReplies_empty len dec x ℓ) ho
    have hn : n i = (e, d) := (Prod.mk.inj hi').1
    have hdd : OkDepth len al (n i) := by rw [hn]; exact hd
    exact ⟨i, decPA_eq len enc dec al x ℓ henc hD hL g hτ' hi hdd, hi'⟩

/-- A hit of the verification of the decisive opening, regular or alias, is a bad cell in
    the log of the replay followed by the verification. -/
theorem verHitA_mem_log (hlen : ∀ e, 1 ≤ len e) (hal : AliasOK len enc dec al) (g : D → Y)
    (a : Tree D Y (Sel E) B t)
    (hV : VerHit len enc dec secrets allowed adm ht x ℓ g a ∨
      AliasVerHit len enc dec al secrets allowed adm ht x ℓ g a) :
    ∃ q ∈ tableQueryLog (replay len enc dec x ℓ allowed (finVA len enc dec al x ℓ) a
        Requests.empty) g,
      badVA len enc dec al x ℓ allowed secrets adm ht a q.1 g := by
  rcases hV with ⟨e, d, s, j, hdec, hj, hnq, hnp, hval⟩ | ⟨e, s, hdec, hs, hnq, hnp, hval⟩
  · have hd : d < len e := by omega
    have hrob := decRobA_of_decSel len enc dec al x ℓ allowed secrets adm ht henc hD hL g a hdec
      (Or.inl hd)
    unfold decSel at hdec
    rcases ho : outcome len enc dec secrets allowed adm ht x ℓ g a with _ | ⟨n, sA, τ'⟩
    · simp [ho] at hdec
    · simp only [ho, Option.map_eq_some_iff] at hdec
      obtain ⟨i, hi, hi'⟩ := hdec
      have hτ' : GoodReplies len dec x ℓ τ' :=
        goodReplies_of_run len enc dec x ℓ allowed secrets adm ht henc hD hL g rfl a
          Requests.empty (goodReplies_empty len dec x ℓ) ho
      have hn : n i = (e, d) := (Prod.mk.inj hi').1
      have hs : sA i = s := (Prod.mk.inj hi').2
      have hdd : OkDepth len al (n i) := by rw [hn]; exact Or.inl hd
      have hdecP := decPA_eq len enc dec al x ℓ henc hD hL g hτ' hi hdd
      refine ⟨⟨enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j s),
        g (enc e (d + j) (walk enc dec (table len enc dec x ℓ g) e d j s))⟩, ?_, hnq, hnp,
        e, d, s, d + j, hrob, by omega, hval⟩
      refine mem_replay_of_run len enc dec x ℓ allowed (finVA len enc dec al x ℓ) secrets adm ht
        henc hD hL g rfl a Requests.empty ho ?_
      simp only [finVA, hdecP, hn, hs, hd, ↓reduceIte]
      exact mem_verify len enc dec x ℓ g e _ d s j hj ((lookup_eq_none_iff len enc dec x ℓ).mpr hnp)
  · have hdA : OkDepth len al (e, len e) := Or.inr ⟨rfl, hs⟩
    have hrob := decRobA_of_decSel len enc dec al x ℓ allowed secrets adm ht henc hD hL g a hdec hdA
    unfold decSel at hdec
    rcases ho : outcome len enc dec secrets allowed adm ht x ℓ g a with _ | ⟨n, sA, τ'⟩
    · simp [ho] at hdec
    · simp only [ho, Option.map_eq_some_iff] at hdec
      obtain ⟨i, hi, hi'⟩ := hdec
      have hτ' : GoodReplies len dec x ℓ τ' :=
        goodReplies_of_run len enc dec x ℓ allowed secrets adm ht henc hD hL g rfl a
          Requests.empty (goodReplies_empty len dec x ℓ) ho
      have hn : n i = (e, len e) := (Prod.mk.inj hi').1
      have hsA : sA i = s := (Prod.mk.inj hi').2
      have hdd : OkDepth len al (n i) := by rw [hn]; exact hdA
      have hdecP := decPA_eq len enc dec al x ℓ henc hD hL g hτ' hi hdd
      have hlt : ¬ (len e < len e) := lt_irrefl _
      have hl := (lookup_eq_none_iff len enc dec x ℓ).mpr hnp
      refine ⟨⟨al.enc e s, g (al.enc e s)⟩, ?_, hnq, hnp, e, len e, s, len e - 1, hrob,
        by have := hlen e; omega, ?_⟩
      · refine mem_replay_of_run len enc dec x ℓ allowed (finVA len enc dec al x ℓ) secrets adm ht
          henc hD hL g rfl a Requests.empty ho ?_
        simp only [finVA, hdecP, hn, hsA, hlt, ↓reduceIte, step, hl, tableQueryLog_query_bind]
        simp [hn, hsA]
      · show dec e (len e - 1) (g (al.enc e s)) = chainVal dec x ℓ e (len e - 1 + 1)
        rw [← hal.dec_last e hs, Nat.sub_add_cancel (hlen e)]
        exact hval

end hyp

end aliasFresh

end Fresh

end Introspection.Malleable.Chain
