import Introspection.Malleable.Chain.AliasBasic

/-! Secrets drawn again, with alias openings: an alias point is a chain point of a refused
    candidate.

    `aliasHidT_le`: in the ideal game of all candidates in which the adversary sees the
    commitments of the selected candidates under `tableJ` (`inpJ`), an alias point of the
    output of the run against `tableJ` is a chain point of a candidate that is not selected
    (`AliasHidT`) with probability at most `E·(T+1)·t·c0`. This is the alias analogue of
    `badT_le` (`Chain/RedrawHidden.lean`), and the verification of an alias opening reads
    one point, not `L`.

    Proof. By `hal.prog`, an alias point that is a chain point `enc i d (chainVal k d)`,
    `d < len i`, has `d = 0`: it is the point of the secret of the candidate `k = idx i j`.
    So `AliasHidT` implies, for some entry `i` and candidate `j ≠ sel Dset (topsB len dec x ℓ) i`,
    that `enc i 0 (x (idx i j))` is one of the at most `t` alias points of the output
    (`aliasPts_length`). Union bound over `(i, j)`, as in `ev_of_badT`. Fix `(i, j)`; this is
    `seed_le` of `RedrawHidden.lean` with the list of alias points of the output of the
    run in place of `reads`: redraw the seed `r (idx i j)` (`Program.resample_fin`) and
    draw it after the tree (`prEvent_bind_bind_swap`); the alias points are functions of
    `pick x J`, `pick ℓ J`, `g` and the tree, which contain neither the seed nor the row
    `ℓ (idx i j)` when `j ≠ J i` (`topsB_congr`, `pick_eq_of_ne`, `inpJ_eq`), so
    `late_hit` gives probability at most `t·c0` (`hguess`, `henc`). The helpers `late_hit`,
    `topsB_congr`, `pick_eq_of_ne`, `inpJ_eq` are private in `RedrawHidden.lean`, so this file
    has its own copies (the last three with a prime). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

variable {A R B D Y : Type} {E T t L : ℕ}
  [Fintype D] [DecidableEq D] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (al : Alias E B D Y) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-! ## Helpers, copied from `RedrawHidden.lean` where they are private -/

/-- A guess `φ u` at a value drawn after a list of at most `m` points: if the event `P`
    forces a condition `G` under which the draw of the list does not read `u`, and forces
    `φ u` into the list, its probability is at most `m` times the bound `c` on each point. -/
private theorem late_hit {D U β : Type} (mu : ProbComp U) (A : U → ProbComp β) (A0 : ProbComp β)
    (P : U → β → Prop) (G : Prop) (φ : U → D) (S : β → List D) (c : ℝ≥0∞) (m : ℕ)
    (hc : ∀ y, Pr{let u ← mu}[φ u = y] ≤ c) (hA : G → ∀ u, A u = A0)
    (hS : ∀ a ∈ support A0, (S a).length ≤ m) (hP : ∀ u a, P u a → G ∧ φ u ∈ S a) :
    Pr{let u ← mu; let a ← A u}[P u a] ≤ m * c := by
  by_cases hG : G
  · simp only [hA hG]
    refine (CommitReveal.prEvent_bind_mono _ _ _ fun u _ =>
      prEvent_mono _ _ (fun a => φ u ∈ S a) fun a h => (hP u a h).2).trans ?_
    refine le_of_eq_of_le (prEvent_bind_map_swap mu A0 fun u a => φ u ∈ S a) ?_
    refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
    calc Pr{let u ← mu}[φ u ∈ S a]
        ≤ Pr{let u ← mu}[∃ n : Fin (S a).length, φ u = (S a).get n] :=
          prEvent_mono _ _ _ fun u h => (List.mem_iff_get.mp h).imp fun _ hn => hn.symm
      _ ≤ Fintype.card (Fin (S a).length) * c := prEvent_exists_le_card_mul _ _ fun _ => hc _
      _ ≤ m * c := by
          rw [Fintype.card_fin]
          gcongr
          exact_mod_cast hS a ha
  · exact (CommitReveal.prEvent_bind_le _ _ fun u _ =>
      (prEvent_eq_zero_of_forall_not _ _ fun a h => hG (hP u a h).1).le).trans zero_le

omit [Fintype D] [DecidableEq D] [SampleableType Y] [SampleableType R] [DecidableEq B] in
/-- The commitments read only the last links. -/
private theorem topsB_congr' (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    {x x' : Fin (E * (T + 1)) → B} {ℓ ℓ' : Fin (E * (T + 1)) → Fin L → Y}
    (h : ∀ i j m (hm : m < L), len i = m + 1 → ℓ (idx i j) ⟨m, hm⟩ = ℓ' (idx i j) ⟨m, hm⟩) :
    topsB len dec x ℓ = topsB len dec x' ℓ' := by
  funext i j
  obtain ⟨m, hm⟩ : ∃ m, len i = m + 1 := ⟨len i - 1, by have := hlen i; omega⟩
  have hmL : m < L := by have := hL i; omega
  rw [topsB_eq len dec hm hmL, topsB_eq len dec hm hmL, h i j m hmL hm]

omit [Fintype D] [DecidableEq D] [SampleableType Y] [SampleableType R] [DecidableEq B] in
private theorem pick_eq_of_ne' {α : Type} {v v' : Fin (E * (T + 1)) → α}
    {J : Fin E → Fin (T + 1)} {i : Fin E} {j : Fin (T + 1)} (hj : j ≠ J i)
    (h : ∀ k, k ≠ idx i j → v k = v' k) : pick v J = pick v' J := by
  funext i'
  refine h _ fun he => hj ?_
  obtain ⟨rfl, h2⟩ := idx_inj.mp he
  exact h2.symm

omit [Fintype D] [SampleableType Y] in
/-- Off the candidate `idx i j`, which the selection does not keep, the adversary's input
    does not change. -/
private theorem inpJ_eq' {x x' : Fin (E * (T + 1)) → B} {ℓ ℓ' : Fin (E * (T + 1)) → Fin L → Y}
    {i : Fin E} {j : Fin (T + 1)} (htop : topsB len dec x ℓ = topsB len dec x' ℓ')
    (hj : j ≠ sel Dset (topsB len dec x ℓ) i) (hx : ∀ k, k ≠ idx i j → x' k = x k)
    (hℓ : ∀ k, k ≠ idx i j → ℓ' k = ℓ k) (g : D → Y) :
    inpJ len enc dec Dset x' ℓ' g = inpJ len enc dec Dset x ℓ g := by
  unfold inpJ inpSel tableJ
  rw [← htop, pick_eq_of_ne' hj hx, pick_eq_of_ne' hj hℓ]

/-! ## The alias points of the run -/

/-- The alias points of the output of the run of `a` against the key `xs` under `table xs ls g`. -/
private noncomputable def aliasOut (xs : Fin E → B) (ls : Fin E → Fin L → Y) (g : D → Y)
    (a : Tree D Y (Sel E) B t) : List D :=
  match outcome len enc dec (oneShot aux f) allowed adm ht xs ls g a with
  | some (n, s, _) => aliasPts len al n s
  | none => []

omit [Fintype D] [SampleableType Y] in
private theorem aliasOut_length (xs : Fin E → B) (ls : Fin E → Fin L → Y) (g : D → Y)
    (a : Tree D Y (Sel E) B t) :
    (aliasOut len enc dec al aux f allowed adm ht xs ls g a).length ≤ t := by
  unfold aliasOut
  split
  · exact aliasPts_length len al _ _
  · simp

/-- Candidate `j` of entry `i` is not selected and the alias point of the output is the point
    of its secret. -/
private def AliasEv (i : Fin E) (j : Fin (T + 1)) (x : Fin (E * (T + 1)) → B)
    (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  0 < len i ∧ j ≠ sel Dset (topsB len dec x ℓ) i ∧
    enc i 0 (chainVal (decB dec) x ℓ (idx i j) 0) ∈
      aliasOut len enc dec al aux f allowed adm ht (pick x (sel Dset (topsB len dec x ℓ)))
        (pick ℓ (sel Dset (topsB len dec x ℓ))) g a

omit [Fintype D] [SampleableType Y] in
private theorem ev_of_aliasHidT (hal : AliasOK len enc dec al) {x : Fin (E * (T + 1)) → B}
    {ℓ : Fin (E * (T + 1)) → Fin L → Y} {g : D → Y} {a : Tree D Y (Sel E) B t}
    (h : AliasHidT len enc dec al Dset aux f allowed adm ht x ℓ g a) :
    ∃ i j, AliasEv len enc dec al Dset aux f allowed adm ht i j x ℓ g a := by
  obtain ⟨n, s, τ, ho, y, hy, i, j, d, hj, hd, hyd⟩ := h
  obtain ⟨c, h1, h2, h3⟩ := (mem_aliasPts len al).mp hy
  obtain ⟨hd0, -, -⟩ := hal.prog (n c).1 h2 (s c) i d _ hd (h3.trans hyd.symm)
  subst hd0
  refine ⟨i, j, hd, hj, ?_⟩
  rw [hyd]
  unfold aliasOut
  rw [ho]
  exact hy

omit [Fintype D] [SampleableType Y] in
/-- Off the candidate `idx i j`, which the selection does not keep, the alias points do not
    change. -/
private theorem ev_view' {x x' : Fin (E * (T + 1)) → B} {ℓ ℓ' : Fin (E * (T + 1)) → Fin L → Y}
    {g : D → Y} {a : Tree D Y (Sel E) B t} {i : Fin E} {j : Fin (T + 1)}
    (htop : topsB len dec x ℓ = topsB len dec x' ℓ') (hx : ∀ k, k ≠ idx i j → x' k = x k)
    (hℓ : ∀ k, k ≠ idx i j → ℓ' k = ℓ k)
    (h : AliasEv len enc dec al Dset aux f allowed adm ht i j x' ℓ' g a) :
    j ≠ sel Dset (topsB len dec x ℓ) i ∧
      enc i 0 (chainVal (decB dec) x' ℓ' (idx i j) 0) ∈
        aliasOut len enc dec al aux f allowed adm ht (pick x (sel Dset (topsB len dec x ℓ)))
          (pick ℓ (sel Dset (topsB len dec x ℓ))) g a := by
  obtain ⟨_, hj, hm⟩ := h
  rw [← htop] at hj hm
  rw [pick_eq_of_ne' hj hx, pick_eq_of_ne' hj hℓ] at hm
  exact ⟨hj, hm⟩

/-- The secret of a candidate that is not selected is an alias point of the output with
    probability at most `t·c0`. -/
private theorem aliasSeed_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (i : Fin E) (j : Fin (T + 1)) :
    Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
      AliasEv len enc dec al Dset aux f allowed adm ht i j w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      (t : ℝ≥0∞) * c0 := by
  simp only [bigGame, bigSecrets, prEvent_norm]
  refine CommitReveal.prEvent_bind_le _ _ fun a' _ => ?_
  rw [Program.resample_fin (idx i j), prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun r _ => ?_
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun ℓ _ => ?_
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun g _ => ?_
  obtain ⟨X, hX⟩ : ∃ X : Fin (E * (T + 1)) → B, X = fun k => f a' (ent k) (r k) := ⟨_, rfl⟩
  have hx : ∀ u k, k ≠ idx i j → f a' (ent k) (Function.update r (idx i j) u k) = X k :=
    fun u k hk => by rw [hX, Function.update_of_ne hk]
  have htop : ∀ u, topsB len dec X ℓ =
      topsB len dec (fun k => f a' (ent k) (Function.update r (idx i j) u k)) ℓ :=
    fun u => topsB_congr' len dec hL hlen fun _ _ _ _ _ => rfl
  refine late_hit ($ᵗ R) _ (adv (inpJ len enc dec Dset X ℓ g)) _
    (j ≠ sel Dset (topsB len dec X ℓ) i) (fun u => enc i 0 (f a' i u))
    (aliasOut len enc dec al aux f allowed adm ht (pick X (sel Dset (topsB len dec X ℓ)))
      (pick ℓ (sel Dset (topsB len dec X ℓ))) g) c0 t ?_ ?_ ?_ ?_
  · intro y
    by_cases hy : ∃ b, enc i 0 b = y
    · obtain ⟨b, rfl⟩ := hy
      exact (prEvent_mono _ _ (fun u => f a' i u = b) fun u hu =>
        henc _ _ _ _ _ _ hu).trans (hguess a' i b)
    · exact (prEvent_eq_zero_of_forall_not _ _ fun u hu => hy ⟨_, hu⟩).le.trans zero_le
  · exact fun hj u =>
      congrArg adv (inpJ_eq' len enc dec Dset (htop u) hj (hx u) (fun _ _ => rfl) g)
  · exact fun a _ => aliasOut_length len enc dec al aux f allowed adm ht _ _ _ _
  · intro u a h
    obtain ⟨hj, hm⟩ := ev_view' len enc dec al Dset aux f allowed adm ht (htop u) (hx u)
      (fun _ _ => rfl) h
    refine ⟨hj, ?_⟩
    convert hm using 3
    simp [chainVal]

/-- An alias point of the output of the run against `tableJ` is a chain point of a candidate
    that is not selected with probability at most `E·(T+1)·t·c0`. -/
theorem aliasHidT_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (hal : AliasOK len enc dec al)
    (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
      AliasHidT len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      ((E * (T + 1) * t : ℕ) : ℝ≥0∞) * c0 := by
  calc _ ≤ Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
          ∃ i j, AliasEv len enc dec al Dset aux f allowed adm ht i j w.1 w.2.1 w.2.2.1
            w.2.2.2] :=
        prEvent_mono _ _ _ fun w h => ev_of_aliasHidT len enc dec al Dset aux f allowed adm ht hal h
    _ ≤ ∑ i, ∑ j, Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
          AliasEv len enc dec al Dset aux f allowed adm ht i j w.1 w.2.1 w.2.2.1 w.2.2.2] :=
        (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun i _ => prEvent_exists_le _ _)
    _ ≤ ∑ _i : Fin E, ∑ _j : Fin (T + 1), (t : ℝ≥0∞) * c0 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          aliasSeed_le len enc dec al Dset aux f allowed adm ht hL hlen henc c0 hguess adv i j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Redraw

end Introspection.Malleable.Chain
