import Introspection.Malleable.Chain.RedrawBasic

/-! Secrets drawn again: the run reads a chain point of a refused candidate.

    * `badT_le`: in the ideal game of all candidates in which the adversary sees
      the commitments of the selected candidates under `tableJ` (`inpJ`), the run
      against `tableJ` or the verification of its output evaluates a chain point of
      a candidate that is not selected with probability at most
      `(Q + t·L)·(E·(T+1)·L)·(c0 + 1/M)`.

    Proof. Union bound over the candidates `k = idx i j` and the depths `d < L`
    (`ev_of_badT`). Fix `k` and `d`; the event (`Ev`) is that `d < len i`,
    `j ≠ J i`, `J = sel Dset (topsB len dec x ℓ)`, and one of the points read
    (`reads`: the at most `Q` queries of the run, by `hQ`, and the at most `t·L`
    points `VerPt` of the verification of its output, by `hL`) is the chain point
    `enc i d (chainVal (decB dec) x ℓ k d)`. That chain point reads only the seed
    `r k` (depth `0`) or the link `ℓ k (d - 1)`, an inner link since `d < len i`.
    `J` reads only the last links (`topsB_eq`, with `hlen`, `hL`), and when
    `j ≠ J i` the input `inpJ` and the points read are functions of `pick x J`,
    `pick ℓ J` and `g`, which contain neither `r k` nor the row `ℓ k`. Redraw that
    seed (`Program.resample_fin`) or that link (`Guess.prEvent_resample_cell`) and
    draw it after the tree (`prEvent_bind_bind_swap`): the points read are then
    fixed (`late_hit`), and each one is the chain point at depth `0` with probability
    at most `c0` (`hguess`, `henc` makes the secret unique) and the one at a depth
    `d ≥ 1` with probability at most `1/M` (`hinj`, `henc`). That is at most
    `(Q + t·L)·(c0 + 1/M)` for each of the `E·(T+1)·L` choices of `(i, j, d)`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

/-- A run queries at most as many points as the tree allows. -/
private theorem queries_length {X V K P N S : Type} {t : ℕ} (sch : Scheme X V K P N S t) (H : X → V)
    (k : K) (a : Tree X V N S t) (τ : Requests N S t) (q : ℕ) (hq : a.Within q) :
    (queries sch H k a τ).length ≤ q := by
  induction a generalizing τ q with
  | done n s => simp [queries]
  | query y next ih =>
    cases hq with
    | query _ _ q hq =>
      simp only [queries, List.length_cons]
      exact Nat.succ_le_succ (ih _ τ q (hq _))
  | request i n next ih =>
    cases hq with
    | request _ _ _ _ hq =>
      rw [queries]
      split
      · exact ih _ _ _ (hq _)
      · simp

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

variable {A R B D Y : Type} {E T t L : ℕ}
  [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [SampleableType R] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (Dset : Finset B)
  (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-! ## The points read -/

/-- The points that the verification of the output `(n, s)` evaluates under `H`. -/
private def verPts (H : D → Y) (n : Fin t → Sel E) (s : Fin t → B) : List D :=
  (List.finRange t).flatMap fun c => (List.range (len (n c).1 - (n c).2)).map fun j =>
    enc (n c).1 ((n c).2 + j) (walk enc dec H (n c).1 (n c).2 j (s c))

omit [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y]
  [DecidableEq B] in
private theorem verPts_length (hL : ∀ e, len e ≤ L) (H : D → Y) (n : Fin t → Sel E)
    (s : Fin t → B) : (verPts len enc dec H n s).length ≤ t * L := by
  rw [verPts, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ L ?_).trans (by simp)
  intro m hm
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
  simp only [List.length_map, List.length_range]
  exact (Nat.sub_le _ _).trans (hL _)

omit [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y]
  [DecidableEq B] in
private theorem mem_verPts {H : D → Y} {n : Fin t → Sel E} {s : Fin t → B} {y : D}
    (h : VerPt len enc dec H n s y) : y ∈ verPts len enc dec H n s := by
  obtain ⟨c, j, hj, rfl⟩ := h
  exact List.mem_flatMap.mpr
    ⟨c, List.mem_finRange c, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

/-- The points that the run of `a` against the key `xs` under `table xs ls g` queries,
    then the points that the verification of its output evaluates. -/
private noncomputable def reads (xs : Fin E → B) (ls : Fin E → Fin L → Y) (g : D → Y)
    (a : Tree D Y (Sel E) B t) : List D :=
  advQueries len enc dec (oneShot aux f) allowed adm ht xs ls g a ++
    match outcome len enc dec (oneShot aux f) allowed adm ht xs ls g a with
    | some (n, s, _) => verPts len enc dec (table len enc dec xs ls g) n s
    | none => []

omit [Fintype D] [Fintype Y] [SampleableType Y] in
private theorem reads_length (hL : ∀ e, len e ≤ L) (xs : Fin E → B) (ls : Fin E → Fin L → Y)
    (g : D → Y) {a : Tree D Y (Sel E) B t} {Q : ℕ} (hq : a.Within Q) :
    (reads len enc dec aux f allowed adm ht xs ls g a).length ≤ Q + t * L := by
  rw [reads, List.length_append]
  refine Nat.add_le_add (queries_length _ _ _ _ _ _ hq) ?_
  split
  · exact verPts_length len enc dec hL _ _ _
  · simp

/-- Candidate `j` of entry `i` is not selected and its chain point at depth `d` is read. -/
private def Ev (i : Fin E) (j : Fin (T + 1)) (d : ℕ) (x : Fin (E * (T + 1)) → B)
    (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  d < len i ∧ j ≠ sel Dset (topsB len dec x ℓ) i ∧
    enc i d (chainVal (decB dec) x ℓ (idx i j) d) ∈
      reads len enc dec aux f allowed adm ht (pick x (sel Dset (topsB len dec x ℓ)))
        (pick ℓ (sel Dset (topsB len dec x ℓ))) g a

omit [Fintype D] [Fintype Y] [SampleableType Y] in
private theorem ev_of_badT (hL : ∀ e, len e ≤ L) {x : Fin (E * (T + 1)) → B}
    {ℓ : Fin (E * (T + 1)) → Fin L → Y} {g : D → Y} {a : Tree D Y (Sel E) B t}
    (h : BadT len enc dec Dset aux f allowed adm ht x ℓ g a) :
    ∃ i j, ∃ d : Fin L, Ev len enc dec Dset aux f allowed adm ht i j d x ℓ g a := by
  rcases h with ⟨y, hy, i, j, d, hj, hd, rfl⟩ | ⟨n, s, τ, ho, y, hv, i, j, d, hj, hd, rfl⟩
  · exact ⟨i, j, ⟨d, hd.trans_le (hL i)⟩, hd, hj, List.mem_append_left _ hy⟩
  · refine ⟨i, j, ⟨d, hd.trans_le (hL i)⟩, hd, hj, List.mem_append_right _ ?_⟩
    rw [ho]
    exact mem_verPts len enc dec hv

/-! ## What the selection and the run read -/

omit [Fintype Y] [SampleableType Y] [DecidableEq B] in
/-- The commitments read only the last links. -/
private theorem topsB_congr (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    {x x' : Fin (E * (T + 1)) → B} {ℓ ℓ' : Fin (E * (T + 1)) → Fin L → Y}
    (h : ∀ i j m (hm : m < L), len i = m + 1 → ℓ (idx i j) ⟨m, hm⟩ = ℓ' (idx i j) ⟨m, hm⟩) :
    topsB len dec x ℓ = topsB len dec x' ℓ' := by
  funext i j
  obtain ⟨m, hm⟩ : ∃ m, len i = m + 1 := ⟨len i - 1, by have := hlen i; omega⟩
  have hmL : m < L := by have := hL i; omega
  rw [topsB_eq len dec hm hmL, topsB_eq len dec hm hmL, h i j m hmL hm]

private theorem pick_eq_of_ne {α : Type} {v v' : Fin (E * (T + 1)) → α} {J : Fin E → Fin (T + 1)}
    {i : Fin E} {j : Fin (T + 1)} (hj : j ≠ J i) (h : ∀ k, k ≠ idx i j → v k = v' k) :
    pick v J = pick v' J := by
  funext i'
  refine h _ fun he => hj ?_
  obtain ⟨rfl, h2⟩ := idx_inj.mp he
  exact h2.symm

omit [Fintype D] [Fintype Y] [SampleableType Y] in
/-- Off the candidate `idx i j`, which the selection does not keep, the adversary's input
    does not change. -/
private theorem inpJ_eq {x x' : Fin (E * (T + 1)) → B} {ℓ ℓ' : Fin (E * (T + 1)) → Fin L → Y}
    {i : Fin E} {j : Fin (T + 1)} (htop : topsB len dec x ℓ = topsB len dec x' ℓ')
    (hj : j ≠ sel Dset (topsB len dec x ℓ) i) (hx : ∀ k, k ≠ idx i j → x' k = x k)
    (hℓ : ∀ k, k ≠ idx i j → ℓ' k = ℓ k) (g : D → Y) :
    inpJ len enc dec Dset x' ℓ' g = inpJ len enc dec Dset x ℓ g := by
  unfold inpJ inpSel tableJ
  rw [← htop, pick_eq_of_ne hj hx, pick_eq_of_ne hj hℓ]

omit [Fintype D] [Fintype Y] [SampleableType Y] in
/-- Off the candidate `idx i j`, which the selection does not keep, the points read do not
    change. -/
private theorem ev_view {x x' : Fin (E * (T + 1)) → B} {ℓ ℓ' : Fin (E * (T + 1)) → Fin L → Y}
    {g : D → Y} {a : Tree D Y (Sel E) B t} {i : Fin E} {j : Fin (T + 1)} {d : ℕ}
    (htop : topsB len dec x ℓ = topsB len dec x' ℓ') (hx : ∀ k, k ≠ idx i j → x' k = x k)
    (hℓ : ∀ k, k ≠ idx i j → ℓ' k = ℓ k)
    (h : Ev len enc dec Dset aux f allowed adm ht i j d x' ℓ' g a) :
    j ≠ sel Dset (topsB len dec x ℓ) i ∧
      enc i d (chainVal (decB dec) x' ℓ' (idx i j) d) ∈
        reads len enc dec aux f allowed adm ht (pick x (sel Dset (topsB len dec x ℓ)))
          (pick ℓ (sel Dset (topsB len dec x ℓ))) g a := by
  obtain ⟨_, hj, hm⟩ := h
  rw [← htop] at hj hm
  rw [pick_eq_of_ne hj hx, pick_eq_of_ne hj hℓ] at hm
  exact ⟨hj, hm⟩

/-! ## One candidate and one depth -/

omit [Fintype Y] in
/-- The seed of a candidate that is not selected is read with probability at most
    `(Q + t·L)·c0`. -/
private theorem seed_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (i : Fin E) (j : Fin (T + 1)) :
    Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
      Ev len enc dec Dset aux f allowed adm ht i j 0 w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      ((Q + t * L : ℕ) : ℝ≥0∞) * c0 := by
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
    fun u => topsB_congr len dec hL hlen fun _ _ _ _ _ => rfl
  refine late_hit ($ᵗ R) _ (adv (inpJ len enc dec Dset X ℓ g)) _
    (j ≠ sel Dset (topsB len dec X ℓ) i) (fun u => enc i 0 (f a' i u))
    (reads len enc dec aux f allowed adm ht (pick X (sel Dset (topsB len dec X ℓ)))
      (pick ℓ (sel Dset (topsB len dec X ℓ))) g) c0 (Q + t * L) ?_ ?_ ?_ ?_
  · intro y
    by_cases hy : ∃ b, enc i 0 b = y
    · obtain ⟨b, rfl⟩ := hy
      exact (prEvent_mono _ _ (fun u => f a' i u = b) fun u hu =>
        henc _ _ _ _ _ _ hu).trans (hguess a' i b)
    · exact (prEvent_eq_zero_of_forall_not _ _ fun u hu => hy ⟨_, hu⟩).le.trans zero_le
  · exact fun hj u =>
      congrArg adv (inpJ_eq len enc dec Dset (htop u) hj (hx u) (fun _ _ => rfl) g)
  · exact fun a ha => reads_length len enc dec aux f allowed adm ht hL _ _ _ (hQ _ a ha)
  · intro u a h
    obtain ⟨hj, hm⟩ := ev_view len enc dec Dset aux f allowed adm ht (htop u) (hx u)
      (fun _ _ => rfl) h
    refine ⟨hj, ?_⟩
    convert hm using 3
    simp [chainVal]

/-- The chain point at depth `d' + 1` of a candidate that is not selected is read with
    probability at most `(Q + t·L)/M`. -/
private theorem link_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (i : Fin E) (j : Fin (T + 1)) (d' : ℕ)
    (hdL : d' + 1 < L) :
    Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
      Ev len enc dec Dset aux f allowed adm ht i j (d' + 1) w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      ((Q + t * L : ℕ) : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  by_cases hdi : d' + 1 < len i
  swap
  · exact (prEvent_eq_zero_of_forall_not _ _ fun w h => hdi h.1).le.trans zero_le
  have hd : d' < L := by omega
  simp only [bigGame, prEvent_norm]
  refine CommitReveal.prEvent_bind_le _ _ fun x _ => ?_
  rw [Guess.prEvent_resample_cell (idx i j) ⟨d', hd⟩, prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun ℓ _ => ?_
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun g _ => ?_
  have hℓ : ∀ w k, k ≠ idx i j →
      Function.update ℓ (idx i j) (Function.update (ℓ (idx i j)) ⟨d', hd⟩ w) k = ℓ k :=
    fun w k hk => Function.update_of_ne hk _ _
  have htop : ∀ w, topsB len dec x ℓ = topsB len dec x
      (Function.update ℓ (idx i j) (Function.update (ℓ (idx i j)) ⟨d', hd⟩ w)) := by
    refine fun w => topsB_congr len dec hL hlen fun i₂ j₂ m hm hlm =>
      (Guess.update_ℓ_apply fun h => ?_).symm
    obtain ⟨rfl, -⟩ := idx_inj.mp h.1
    have hmd : m = d' := congrArg Fin.val h.2
    omega
  refine late_hit ($ᵗ Y) _ (adv (inpJ len enc dec Dset x ℓ g)) _
    (j ≠ sel Dset (topsB len dec x ℓ) i) (fun w => enc i (d' + 1) (dec i d' w))
    (reads len enc dec aux f allowed adm ht (pick x (sel Dset (topsB len dec x ℓ)))
      (pick ℓ (sel Dset (topsB len dec x ℓ))) g) _ (Q + t * L) ?_ ?_ ?_ ?_
  · intro y
    refine (Coincide.prEvent_fibre_le (fun w => enc i (d' + 1) (dec i d' w)) y 1 ?_).trans
      (by simp)
    exact Finset.card_le_one.mpr fun a ha b hb => hinj i d' hdi (henc _ _ _ _ _ _
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
  · exact fun hj w =>
      congrArg adv (inpJ_eq len enc dec Dset (htop w) hj (fun _ _ => rfl) (hℓ w) g)
  · exact fun a ha => reads_length len enc dec aux f allowed adm ht hL _ _ _ (hQ _ a ha)
  · intro w a h
    obtain ⟨hj, hm⟩ := ev_view len enc dec Dset aux f allowed adm ht (htop w)
      (fun _ _ => rfl) (hℓ w) h
    refine ⟨hj, ?_⟩
    convert hm using 3
    simp [chainVal, hd, decB]

/-- A read of a chain point of a candidate that is not selected has probability at most
    `(Q + t·L)·(E·(T+1)·L)·(c0 + 1/M)`. -/
theorem badT_le (hL : ∀ e, len e ≤ L) (hlen : ∀ e, 1 ≤ len e)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (c0 : ℝ≥0∞) (hguess : ∀ a i v, Pr{let r ← $ᵗ R}[f a i r = v] ≤ c0)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
      BadT len enc dec Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      ((Q + t * L : ℕ) : ℝ≥0∞) * ((E * (T + 1) * L : ℕ) : ℝ≥0∞) *
        (c0 + (Fintype.card Y : ℝ≥0∞)⁻¹) := by
  have hev : ∀ i j (d : Fin L),
      Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
        Ev len enc dec Dset aux f allowed adm ht i j d w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
        ((Q + t * L : ℕ) : ℝ≥0∞) * (c0 + (Fintype.card Y : ℝ≥0∞)⁻¹) := by
    rintro i j ⟨_ | d', hd⟩
    · exact (seed_le len enc dec Dset aux f allowed adm ht hL hlen henc c0 hguess adv Q hQ i
        j).trans (by gcongr; exact le_self_add)
    · exact (link_le len enc dec Dset aux f allowed adm ht hL hlen henc hinj adv Q hQ i j d'
        hd).trans (by gcongr; exact le_add_self)
  calc _ ≤ Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
          ∃ i j, ∃ d : Fin L,
            Ev len enc dec Dset aux f allowed adm ht i j d w.1 w.2.1 w.2.2.1 w.2.2.2] :=
        prEvent_mono _ _ _ fun w h => ev_of_badT len enc dec Dset aux f allowed adm ht hL h
    _ ≤ ∑ i, ∑ j, ∑ d : Fin L,
          Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
            Ev len enc dec Dset aux f allowed adm ht i j d w.1 w.2.1 w.2.2.1 w.2.2.2] :=
        (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun j _ => prEvent_exists_le _ _))
    _ ≤ ∑ _i : Fin E, ∑ _j : Fin (T + 1), ∑ _d : Fin L,
          ((Q + t * L : ℕ) : ℝ≥0∞) * (c0 + (Fintype.card Y : ℝ≥0∞)⁻¹) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun d _ => hev i j d
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Redraw

end Introspection.Malleable.Chain
