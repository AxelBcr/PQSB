import Introspection.Malleable.Chain.Basic

/-! Proposition 1 for hash chains: naming a chain value that was not disclosed.

    `guessHit_le`: in the ideal game with distinct chain values, the decisive
    opening is the chain value of its own selection `(e, d)`, `d < len e`, with
    probability at most `(Q+1)·(E·ε + E''/|Y|)`, where `ε` bounds the guessing
    probability of each secret given the others and `E'' = ∑ e, (len e - 1)`
    counts the links below the commitments, which are uniform and read through
    the injective maps `dec e k`, `k + 1 < len e`.

    Proof. With distinct chain values the oracle follows the chains: the point
    `enc e k (chainVal e k)` of a chain value below the commitment is answered
    with the link `ℓ e k`, which `dec e k` reads as the next chain value. So every
    reply is a chain value and no request for entry `e` at a depth `≤ d` was
    answered (the decisive opening would follow). Say that the run names depth `k`
    of chain `e` when it queries the point `enc e k (chainVal e k)`, or, for `k = d`,
    when it outputs the decisive opening, which verification hashes first at that
    point. Let `d₀ ≤ d` be the least depth of chain `e` that the run names (`d`
    itself qualifies). The run never queries the point of depth `d₀ - 1`.

    The simulator `simProbes e d₀` replays the run. It answers a query with
    `simTable`, the oracle without the two programmed pairs that mention
    `chainVal e d₀` (the pair of depth `d₀`, whose point holds `chainVal e d₀`, and
    the pair of depth `d₀ - 1`, whose answer `ℓ e (d₀ - 1)` is read as `chainVal e d₀`),
    answers a request with the chain value, stops at a request for `(e, d₀)`, and
    ends with the first output component of valid depth that does not follow from
    the answered requests. It lists its queries and the first point of that
    component. Until the point of `chainVal e d₀` is named the simulator and the
    run agree (`lockstep`), so that point is among its at most `Q + 1` points
    (`cover`), and the simulator does not depend on the coordinate that holds
    `chainVal e d₀` (`simProbes_congr`). The coordinate is the secret `x e` if
    `d₀ = 0`, which the guessing lemma bounds by `(Q+1)·ε` (`coord_zero_le`, with
    at most one candidate `b` per listed point, as `enc e 0` is injective), and the
    uniform link `ℓ e (d₀ - 1)` otherwise, which a redraw bounds by `(Q+1)/|Y|`
    (`coord_succ_le`, with at most one candidate per listed point, as
    `w ↦ enc e d₀ (dec e (d₀ - 1) w)` is injective). A union bound over the
    coordinates `(e, d₀)`, `d₀ < len e`, gives the claim. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Guess

/-! ## Facts about lists and chain values -/

section lists
variable {t : ℕ}

theorem find?_finRange_eq_some_iff (p : Fin t → Bool) (i : Fin t) :
    (List.finRange t).find? p = some i ↔ p i = true ∧ ∀ j : Fin t, j < i → p j = false := by
  rw [← Fin.find?_eq_find?_finRange, Fin.find?_eq_some_iff]

end lists

section chains
variable {B Y : Type} {E L : ℕ} (dec : Fin E → ℕ → Y → B)

theorem chainVal_succ (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (e : Fin E) {j : ℕ}
    (hj : j < L) : chainVal dec x ℓ e (j + 1) = dec e j (ℓ e ⟨j, hj⟩) := by
  simp [chainVal, hj]

/-- Changing the secret `x e` changes no chain value but `chainVal x ℓ e 0`. -/
theorem chainVal_update_x {x : Fin E → B} {ℓ : Fin E → Fin L → Y} {e e' : Fin E}
    {k : ℕ} {w : B} (hk : k ≤ L) (hne : ¬ (e' = e ∧ k = 0)) :
    chainVal dec (Function.update x e w) ℓ e' k = chainVal dec x ℓ e' k := by
  cases k with
  | zero =>
    simp only [chainVal]
    rw [Function.update_of_ne]
    exact fun h => hne ⟨h, rfl⟩
  | succ k => simp [chainVal, show k < L by omega]

/-- Changing the link `ℓ e j` changes no chain value but `chainVal x ℓ e (j + 1)`. -/
theorem chainVal_update_ℓ {x : Fin E → B} {ℓ : Fin E → Fin L → Y} {e e' : Fin E}
    {j : Fin L} {k : ℕ} {w : Y} (hk : k ≤ L) (hne : ¬ (e' = e ∧ k = j.val + 1)) :
    chainVal dec x (Function.update ℓ e (Function.update (ℓ e) j w)) e' k =
      chainVal dec x ℓ e' k := by
  cases k with
  | zero => rfl
  | succ k =>
    have hkL : k < L := by omega
    simp only [chainVal, hkL, ↓reduceDIte]
    by_cases he : e' = e
    · subst he
      rw [Function.update_self, Function.update_of_ne]
      intro h
      exact hne ⟨rfl, by rw [← h]⟩
    · rw [Function.update_of_ne he]

/-- Changing the link `ℓ e j` changes no link but `ℓ e j`. -/
theorem update_ℓ_apply {ℓ : Fin E → Fin L → Y} {e e' : Fin E} {j k : Fin L} {w : Y}
    (hne : ¬ (e' = e ∧ k = j)) :
    Function.update ℓ e (Function.update (ℓ e) j w) e' k = ℓ e' k := by
  by_cases he : e' = e
  · subst he
    rw [Function.update_self, Function.update_of_ne (fun h => hne ⟨rfl, h⟩)]
  · rw [Function.update_of_ne he]

end chains

section decisive
variable {B D Y : Type} {E t : ℕ} (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)

theorem decisive_eq_some_iff {H : D → Y} {n : Fin t → Sel E} {s : Fin t → B}
    {τ : Requests (Sel E) B t} {i : Fin t} :
    decisive enc dec H n s τ = some i ↔
      ¬ Follows enc dec H τ (n i) (s i) ∧
        ∀ j : Fin t, j < i → Follows enc dec H τ (n j) (s j) := by
  classical
  unfold decisive
  rw [find?_finRange_eq_some_iff]
  simp

end decisive

/-! ## The simulator -/

section sim
variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B)

/-- The programmed pairs of the chain values `cv` and the links `ℓ`, without the pairs
    `(e, d₀ - 1)` and `(e, d₀)`, which are the pairs that mention the value `cv e d₀`:
    the point of the pair `(e, d₀)` and the answer of the pair `(e, d₀ - 1)`. -/
def simPairs (cv : Fin E → ℕ → B) (ℓ : Fin E → Fin L → Y) (e : Fin E) (d₀ : ℕ) :
    List (D × Y) :=
  (List.finRange E).flatMap fun e' =>
    ((List.range (len e')).filter fun k => !decide (e' = e ∧ (k = d₀ ∨ k + 1 = d₀))).filterMap
      fun k => if h : k < L then some (enc e' k (cv e' k), ℓ e' ⟨k, h⟩) else none

theorem mem_simPairs {cv : Fin E → ℕ → B} {ℓ : Fin E → Fin L → Y} {e : Fin E} {d₀ : ℕ}
    {p : D × Y} :
    p ∈ simPairs len enc cv ℓ e d₀ ↔ ∃ e' k, ∃ h : k < L, k < len e' ∧
      ¬ (e' = e ∧ (k = d₀ ∨ k + 1 = d₀)) ∧ (enc e' k (cv e' k), ℓ e' ⟨k, h⟩) = p := by
  simp only [simPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨e', k, ⟨hk, hr⟩, hp⟩
    by_cases h : k < L
    · simp only [h, ↓reduceDIte, Option.some.injEq] at hp
      exact ⟨e', k, h, hk, hr, hp⟩
    · simp [h] at hp
  · rintro ⟨e', k, h, hk, hr, rfl⟩
    exact ⟨e', k, ⟨hk, hr⟩, by simp [h]⟩

/-- The pairs `simPairs` depend on the chain values and the links only away from the
    coordinate `(e, d₀)`: the chain value `cv e d₀` and the link `ℓ e (d₀ - 1)`. -/
theorem simPairs_congr {cv cv' : Fin E → ℕ → B} {ℓ ℓ' : Fin E → Fin L → Y} {e : Fin E}
    {d₀ : ℕ} (hcv : ∀ e' k, k ≤ len e' → ¬ (e' = e ∧ k = d₀) → cv e' k = cv' e' k)
    (hℓ : ∀ e' (k : Fin L), ¬ (e' = e ∧ k.val + 1 = d₀) → ℓ e' k = ℓ' e' k) :
    simPairs len enc cv ℓ e d₀ = simPairs len enc cv' ℓ' e d₀ := by
  unfold simPairs
  refine List.flatMap_congr fun e' _ => List.filterMap_congr fun k hk => ?_
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hk
  obtain ⟨hk1, hk2⟩ := hk
  by_cases h : k < L
  · simp only [h, ↓reduceDIte]
    rw [hcv e' k hk1.le (fun h' => hk2 ⟨h'.1, Or.inl h'.2⟩),
      hℓ e' ⟨k, h⟩ (fun h' => hk2 ⟨h'.1, Or.inr h'.2⟩)]
  · simp [h]

open Classical in
/-- The first output component of valid depth whose opening does not follow from the
    requests `τ`. -/
noncomputable def simDecisive (tab : D → Y) (n : Fin t → Sel E) (s : Fin t → B)
    (τ : Requests (Sel E) B t) : Option (Fin t) :=
  (List.finRange t).find? fun i =>
    decide ((n i).2 < len (n i).1) && !decide (Follows enc dec tab τ (n i) (s i))

theorem simDecisive_eq_some {tab : D → Y} {n : Fin t → Sel E} {s : Fin t → B}
    {τ : Requests (Sel E) B t} {i : Fin t} (hi : (n i).2 < len (n i).1)
    (hf : ¬ Follows enc dec tab τ (n i) (s i))
    (hj : ∀ j : Fin t, j < i → ¬ (n j).2 < len (n j).1 ∨ Follows enc dec tab τ (n j) (s j)) :
    simDecisive len enc dec tab n s τ = some i := by
  classical
  unfold simDecisive
  rw [find?_finRange_eq_some_iff]
  refine ⟨by simp [hi, hf], fun j hlt => ?_⟩
  rcases hj j hlt with h | h <;> simp [h]

variable [DecidableEq D]

/-- The oracle of the simulator: the table of `simPairs`, `g` elsewhere. -/
def simTable (cv : Fin E → ℕ → B) (ℓ : Fin E → Fin L → Y) (g : D → Y) (e : Fin E) (d₀ : ℕ) :
    D → Y :=
  fun y => ((simPairs len enc cv ℓ e d₀).lookup y).getD (g y)

/-- With distinct chain values the simulator's oracle is the oracle of the ideal game,
    except at the points of `chainVal e (d₀ - 1)` and `chainVal e d₀`. -/
theorem simTable_eq_table (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (hD : DistinctLow len dec x ℓ) (g : D → Y)
    (e : Fin E) (d₀ : ℕ) {y : D} (h1 : y ≠ enc e d₀ (chainVal dec x ℓ e d₀))
    (h2 : 1 ≤ d₀ → y ≠ enc e (d₀ - 1) (chainVal dec x ℓ e (d₀ - 1))) :
    simTable len enc (chainVal dec x ℓ) ℓ g e d₀ y = table len enc dec x ℓ g y := by
  by_cases hp : Programmed len enc dec x ℓ y
  · obtain ⟨e', k, hk, hkL, rfl⟩ := hp
    rw [table_chainVal len dec henc hD g hk hkL]
    have hret : ¬ (e' = e ∧ (k = d₀ ∨ k + 1 = d₀)) := by
      rintro ⟨rfl, hk' | hk'⟩
      · exact h1 (by rw [hk'])
      · have h0 : 1 ≤ d₀ := by omega
        refine h2 h0 ?_
        have : k = d₀ - 1 := by omega
        rw [this]
    have hmem : (enc e' k (chainVal dec x ℓ e' k), ℓ e' ⟨k, hkL⟩) ∈
        simPairs len enc (chainVal dec x ℓ) ℓ e d₀ :=
      (mem_simPairs len enc).mpr ⟨e', k, hkL, hk, hret, rfl⟩
    unfold simTable
    rw [lookup_eq_some_of_unique hmem]
    · rfl
    · intro q hq hq1
      obtain ⟨e'', k'', hk''L, hk'', _, rfl⟩ := (mem_simPairs len enc).mp hq
      obtain ⟨rfl, rfl⟩ := hD e'' k'' e' k hk'' hk (henc _ _ _ _ _ _ hq1)
      rfl
  · rw [table_of_not_programmed len enc dec x ℓ g hp]
    unfold simTable
    have : (simPairs len enc (chainVal dec x ℓ) ℓ e d₀).lookup y = none := by
      rw [List.lookup_eq_none_iff]
      intro q hq
      obtain ⟨e'', k'', hk''L, hk'', _, rfl⟩ := (mem_simPairs len enc).mp hq
      simp only [bne_iff_ne, ne_eq]
      intro h
      exact hp ⟨e'', k'', hk'', hk''L, h.symm⟩
    simp [this]

/-- Walking the simulator's oracle from a chain value of an entry other than `e`, or deeper
    than `d₀`, follows its chain. -/
theorem walk_simTable (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (hD : DistinctLow len dec x ℓ)
    (hL : ∀ e, len e ≤ L) (g : D → Y) {e e' : Fin E} {d₀ d' j : ℕ} (hd₀ : d₀ < len e)
    (hj : d' + j ≤ len e') (hfar : e' = e → d₀ < d') :
    walk enc dec (simTable len enc (chainVal dec x ℓ) ℓ g e d₀) e' d' j (chainVal dec x ℓ e' d') =
      chainVal dec x ℓ e' (d' + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hq : d' + j < len e' := by omega
    rw [walk_succ, ih (by omega), simTable_eq_table len enc dec henc hD g e d₀ ?_ ?_]
    · exact dec_table_chainVal len dec henc hD g hq (by have := hL e'; omega)
    · intro h
      obtain ⟨h1, h2⟩ := hD e' (d' + j) e d₀ hq hd₀ (henc _ _ _ _ _ _ h)
      have := hfar h1
      omega
    · intro h0 h
      obtain ⟨h1, h2⟩ := hD e' (d' + j) e (d₀ - 1) hq (by omega) (henc _ _ _ _ _ _ h)
      have := hfar h1
      omega

/-- The simulator for the coordinate `(e, d₀)`, run on the tree `a` from the answered requests
    `τ`, with the chain values `cv`, the links `ℓ` and the background table `g`. It lists the
    points the run queries, answered with `simTable`, then the first point of the decisive
    opening. It answers a request with the chain value and stops at a request for `(e, d₀)`. -/
noncomputable def simProbes (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (cv : Fin E → ℕ → B) (ℓ : Fin E → Fin L → Y) (g : D → Y) (e : Fin E) (d₀ : ℕ) :
    Tree D Y (Sel E) B t → Requests (Sel E) B t → List D
  | .done n s, τ =>
    ((simDecisive len enc dec (simTable len enc cv ℓ g e d₀) n s τ).map
      fun i => enc (n i).1 (n i).2 (s i)).toList
  | .query y next, τ =>
    y :: simProbes allowed cv ℓ g e d₀ (next (simTable len enc cv ℓ g e d₀ y)) τ
  | .request i n next, τ =>
    if (τ i).isNone && allowed τ.asked i n then
      if n = (e, d₀) then []
      else simProbes allowed cv ℓ g e d₀ (next (cv n.1 (min n.2 (len n.1))))
        (Function.update τ i (some (n, cv n.1 (min n.2 (len n.1)))))
    else []

section simlemmas
variable (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)

/-- The simulator does not depend on the chain value at the coordinate `(e, d₀)`
    nor on the link below it. -/
theorem simProbes_congr {cv cv' : Fin E → ℕ → B} {ℓ ℓ' : Fin E → Fin L → Y} (g : D → Y)
    (e : Fin E) (d₀ : ℕ) (hd₀ : d₀ < len e)
    (hcv : ∀ e' k, k ≤ len e' → ¬ (e' = e ∧ k = d₀) → cv e' k = cv' e' k)
    (hℓ : ∀ e' (k : Fin L), ¬ (e' = e ∧ k.val + 1 = d₀) → ℓ e' k = ℓ' e' k)
    (a : Tree D Y (Sel E) B t) (τ : Requests (Sel E) B t) :
    simProbes len enc dec allowed cv ℓ g e d₀ a τ =
      simProbes len enc dec allowed cv' ℓ' g e d₀ a τ := by
  have hT : simTable len enc cv ℓ g e d₀ = simTable len enc cv' ℓ' g e d₀ := by
    unfold simTable
    rw [simPairs_congr len enc hcv hℓ]
  induction a generalizing τ with
  | done n s => simp only [simProbes, hT]
  | query y next ih => simp only [simProbes, hT, ih]
  | request i n next ih =>
    simp only [simProbes]
    split
    · split
      · rfl
      · rename_i hc hn
        have hr : cv n.1 (min n.2 (len n.1)) = cv' n.1 (min n.2 (len n.1)) := by
          refine hcv _ _ (min_le_right _ _) fun h => hn ?_
          obtain ⟨h1, h2⟩ := h
          refine Prod.ext h1 ?_
          have : d₀ < len n.1 := h1 ▸ hd₀
          omega
        rw [hr]
        exact ih _ _
    · rfl

/-- The simulator lists at most `Q + 1` points: its queries and one opening. -/
theorem simProbes_length (cv : Fin E → ℕ → B) (ℓ : Fin E → Fin L → Y) (g : D → Y) (e : Fin E)
    (d₀ : ℕ) (a : Tree D Y (Sel E) B t) (τ : Requests (Sel E) B t) (q : ℕ) (hq : a.Within q) :
    (simProbes len enc dec allowed cv ℓ g e d₀ a τ).length ≤ q + 1 := by
  induction a generalizing τ q with
  | done n s =>
    rw [simProbes]
    cases simDecisive len enc dec (simTable len enc cv ℓ g e d₀) n s τ <;> simp
  | query y next ih =>
    cases hq with
    | query _ _ q hq =>
      simp only [simProbes, List.length_cons]
      exact Nat.succ_le_succ (ih _ τ q (hq _))
  | request i n next ih =>
    cases hq with
    | request _ _ _ _ hq =>
      rw [simProbes]
      split
      · split
        · simp
        · exact ih _ _ _ (hq _)
      · simp

end simlemmas

end sim

/-! ## The real run -/

section runs
variable {X V K P N S : Type} {t : ℕ}

/-- The answered requests only grow along a run. -/
theorem run_le (sch : Scheme X V K P N S t) (H : X → V) (k : K) (a : Tree X V N S t) :
    ∀ (τ : Requests N S t) {n s τ'}, run sch H k a τ = some (n, s, τ') → τ.le τ' := by
  induction a with
  | done n s =>
    intro τ n' s' τ' h
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact fun i x hx => hx
  | query y next ih =>
    intro τ n' s' τ' h
    exact ih _ τ h
  | request i n next ih =>
    intro τ n' s' τ' h
    rw [run] at h
    split at h
    · rename_i hc
      have hi : τ i = none := by
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        exact hc.1
      intro j z hj
      refine ih _ _ h j z ?_
      have hji : j ≠ i := fun hji => by rw [hji, hi] at hj; cases hj
      rw [Function.update_of_ne hji, hj]
    · cases h

end runs

section genuine
variable {B : Type} {E t : ℕ} (len : Fin E → ℕ)

/-- Every reply in `τ` is the chain value of its request. -/
def Genuine (cv : Fin E → ℕ → B) (τ : Requests (Sel E) B t) : Prop :=
  ∀ j n r, τ j = some (n, r) → r = cv n.1 (min n.2 (len n.1))

end genuine

section lock
variable {B D Y : Type} {E t L : ℕ} [DecidableEq B] [DecidableEq D] (len : Fin E → ℕ)
  (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The reply to a request under the oracle of the ideal game is the chain value. -/
theorem sign_table (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (hD : DistinctLow len dec x ℓ)
    (hL : ∀ e, len e ≤ L) (g : D → Y) (p : Fin E → B) (i : Fin t) (n : Sel E) :
    (scheme len enc dec secrets allowed adm ht).sign (table len enc dec x ℓ g) (x, p) i n =
      chainVal dec x ℓ n.1 (min n.2 (len n.1)) := by
  have h := walk_table len dec henc hD hL g (e := n.1) (d := 0) (j := min n.2 (len n.1))
    (by have := min_le_right n.2 (len n.1); omega)
  rw [Nat.zero_add] at h
  exact h

omit [DecidableEq B] in
/-- No request for the entry `e` at a depth `≤ d` was answered: the decisive opening
    `chainVal e d` would follow from it. -/
theorem no_request (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (hD : DistinctLow len dec x ℓ)
    (hL : ∀ e, len e ≤ L) (g : D → Y) {τ : Requests (Sel E) B t}
    (hG : Genuine len (chainVal dec x ℓ) τ) {n : Fin t → Sel E} {s : Fin t → B} {i : Fin t}
    {e : Fin E} {d : ℕ} (hdec : decisive enc dec (table len enc dec x ℓ g) n s τ = some i)
    (hn : n i = (e, d)) (hs : s i = chainVal dec x ℓ e d) (hd : d < len e) :
    ∀ j d' r, τ j = some ((e, d'), r) → d < d' := by
  intro j d' r hj
  by_contra hlt
  have hle : d' ≤ d := not_lt.mp hlt
  refine ((decisive_eq_some_iff enc dec).mp hdec).1 ⟨j, d', r, ?_, ?_, ?_⟩
  · rw [hn]; exact hj
  · rw [hn]; exact hle
  · have hr : r = chainVal dec x ℓ e d' := by
      have := hG j _ r hj
      simpa only [min_eq_left (show d' ≤ len e by omega)] using this
    rw [hn, hs, hr]
    have := walk_table len dec henc hD hL g (e := e) (d := d') (j := d - d') (by omega)
    simp only
    rw [this]
    congr 1
    omega

omit [DecidableEq B] in
/-- An output component of valid depth that follows from the requests under the oracle of the
    ideal game also follows under the oracle of the simulator, since the requests on the entry
    `e` are deeper than `d₀`. -/
theorem follows_sim (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (hD : DistinctLow len dec x ℓ)
    (hL : ∀ e, len e ≤ L) (g : D → Y) {e : Fin E} {d₀ d : ℕ} (hd₀ : d₀ ≤ d) (hd : d < len e)
    {τ : Requests (Sel E) B t} (hG : Genuine len (chainVal dec x ℓ) τ)
    (hno : ∀ j d' r, τ j = some ((e, d'), r) → d < d') {n' : Sel E} {y : B}
    (hv : n'.2 < len n'.1) (hf : Follows enc dec (table len enc dec x ℓ g) τ n' y) :
    Follows enc dec (simTable len enc (chainVal dec x ℓ) ℓ g e d₀) τ n' y := by
  obtain ⟨j, d', r, hj, hle, hr⟩ := hf
  refine ⟨j, d', r, hj, hle, ?_⟩
  have hrr : r = chainVal dec x ℓ n'.1 d' := by
    have := hG j _ r hj
    simpa only [min_eq_left (show d' ≤ len n'.1 by omega)] using this
  have h1 := walk_table len dec henc hD hL g (e := n'.1) (d := d') (j := n'.2 - d')
    (by omega)
  have h2 := walk_simTable len enc dec henc hD hL g (e := e) (e' := n'.1) (d₀ := d₀) (d' := d')
    (j := n'.2 - d') (by omega) (by omega)
    (fun h => by have := hno j d' r (by rw [← h]; exact hj); omega)
  rw [hrr] at hr ⊢
  rw [h1] at hr
  rw [h2]
  exact hr

/-- Every reply of the run is the chain value of its request. -/
theorem genuine_run (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (hD : DistinctLow len dec x ℓ)
    (hL : ∀ e, len e ≤ L) (g : D → Y) (p : Fin E → B) (a : Tree D Y (Sel E) B t) :
    ∀ (τ : Requests (Sel E) B t) {n s τ'},
      run (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g) (x, p) a τ =
        some (n, s, τ') →
      Genuine len (chainVal dec x ℓ) τ → Genuine len (chainVal dec x ℓ) τ' := by
  induction a with
  | done n s =>
    intro τ n' s' τ' h hG
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact hG
  | query y next ih =>
    intro τ n' s' τ' h hG
    exact ih _ τ h hG
  | request i n next ih =>
    intro τ n' s' τ' h hG
    rw [run] at h
    split at h
    · refine ih _ _ h (fun j m r hj => ?_)
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        exact sign_table len enc dec secrets allowed adm ht henc hD hL g p _ _
      · rw [Function.update_of_ne hji] at hj
        exact hG j m r hj
    · cases h

/-- The real run and the simulator agree until `chainVal x ℓ e d₀` is named. The run ends in
    the decisive opening `chainVal x ℓ e d` of the selection `(e, d)`, `d₀ ≤ d < len e`;
    either `d = d₀`, or the run queries the point of `chainVal x ℓ e d₀`; and it does not query
    the point of `chainVal x ℓ e (d₀ - 1)`. Then the simulator lists the point of
    `chainVal x ℓ e d₀`. -/
theorem lockstep (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (hD : DistinctLow len dec x ℓ)
    (hL : ∀ e, len e ≤ L) (g : D → Y) (p : Fin E → B) (e : Fin E) {d₀ d : ℕ} (hd₀ : d₀ ≤ d)
    (hd : d < len e) (a : Tree D Y (Sel E) B t) :
    ∀ (τ : Requests (Sel E) B t) (n : Fin t → Sel E) (s : Fin t → B) (τ' : Requests (Sel E) B t),
      run (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g) (x, p) a τ =
        some (n, s, τ') →
      Genuine len (chainVal dec x ℓ) τ →
      (∃ i, decisive enc dec (table len enc dec x ℓ g) n s τ' = some i ∧ n i = (e, d) ∧
        s i = chainVal dec x ℓ e d) →
      (∀ j d' r, τ' j = some ((e, d'), r) → d < d') →
      (d = d₀ ∨ enc e d₀ (chainVal dec x ℓ e d₀) ∈
        queries (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g) (x, p) a
          τ) →
      (1 ≤ d₀ → enc e (d₀ - 1) (chainVal dec x ℓ e (d₀ - 1)) ∉
        queries (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g) (x, p) a
          τ) →
      enc e d₀ (chainVal dec x ℓ e d₀) ∈
        simProbes len enc dec allowed (chainVal dec x ℓ) ℓ g e d₀ a τ := by
  induction a with
  | done n' s' =>
    intro τ n s τ' hrun hG hdec hno hnamed hP
    simp only [run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, rfl⟩ := hrun
    have hdd : d = d₀ := by
      rcases hnamed with h | h
      · exact h
      · simp [queries] at h
    subst hdd
    obtain ⟨i, hi, hn, hs⟩ := hdec
    have hsd : simDecisive len enc dec (simTable len enc (chainVal dec x ℓ) ℓ g e d) n' s' τ =
        some i := by
      refine simDecisive_eq_some len enc dec (by rw [hn]; exact hd) ?_ ?_
      · rintro ⟨j, d', r, hj, hle, _⟩
        rw [hn] at hj hle
        exact absurd (hno j d' r hj) (not_lt.mpr hle)
      · intro j hj
        by_cases hv : (n' j).2 < len (n' j).1
        · exact Or.inr (follows_sim len enc dec henc hD hL g le_rfl hd hG hno hv
            (((decisive_eq_some_iff enc dec).mp hi).2 j hj))
        · exact Or.inl hv
    simp [simProbes, hsd, hs, hn]
  | query y next ih =>
    intro τ n s τ' hrun hG hdec hno hnamed hP
    simp only [run] at hrun
    simp only [queries] at hnamed hP
    simp only [simProbes]
    by_cases hyu : y = enc e d₀ (chainVal dec x ℓ e d₀)
    · exact List.mem_cons.mpr (Or.inl hyu.symm)
    · refine List.mem_cons_of_mem _ ?_
      have hyP : 1 ≤ d₀ → y ≠ enc e (d₀ - 1) (chainVal dec x ℓ e (d₀ - 1)) :=
        fun h0 hy => hP h0 (by rw [hy]; exact List.mem_cons_self)
      rw [simTable_eq_table len enc dec henc hD g e d₀ hyu hyP]
      refine ih _ τ n s τ' hrun hG hdec hno ?_ ?_
      · rcases hnamed with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hyu
          · exact h
      · intro h0 hmem
        exact hP h0 (List.mem_cons_of_mem _ hmem)
  | request i n' next ih =>
    intro τ n s τ' hrun hG hdec hno hnamed hP
    rw [run] at hrun
    split at hrun
    · rename_i hc
      have hc' : ((τ i).isNone && allowed τ.asked i n') = true := hc
      have hsign := sign_table len enc dec secrets allowed adm ht henc hD hL g p i n'
      rw [hsign] at hrun
      have hle := run_le _ _ _ _ _ hrun
      have hτ' : τ' i = some (n', chainVal dec x ℓ n'.1 (min n'.2 (len n'.1))) :=
        hle i (n', chainVal dec x ℓ n'.1 (min n'.2 (len n'.1))) (by simp)
      simp only [queries, hc, ↓reduceIte, hsign] at hnamed hP
      simp only [simProbes, hc', ↓reduceIte]
      by_cases hn : n' = (e, d₀)
      · exfalso
        subst hn
        have := hno i d₀ _ hτ'
        omega
      · simp only [hn, ↓reduceIte]
        refine ih _ _ n s τ' hrun ?_ hdec hno hnamed hP
        intro j m r hj
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rfl
        · rw [Function.update_of_ne hji] at hj
          exact hG j m r hj
    · cases hrun

/-- Whenever the decisive opening is the chain value of its own selection, the simulator of
    some coordinate lists the point of the chain value at that coordinate. The coordinate is
    `(e, d₀)`, where `d₀` is the least depth of chain `e` that the run names. -/
theorem cover (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    {x : Fin E → B} {ℓ : Fin E → Fin L → Y} (hD : Distinct len dec x ℓ)
    (hL : ∀ e, len e ≤ L) (g : D → Y) (a : Tree D Y (Sel E) B t)
    (hG : GuessHit len enc dec secrets allowed adm ht x ℓ g a) :
    ∃ e, ∃ d₀ ∈ Finset.range (len e), enc e d₀ (chainVal dec x ℓ e d₀) ∈
      simProbes len enc dec allowed (chainVal dec x ℓ) ℓ g e d₀ a Requests.empty := by
  classical
  have hD' := Distinct.low len dec hD
  obtain ⟨e, d, hd, hdec⟩ := hG
  have hout : ∃ n s τ', outcome len enc dec secrets allowed adm ht x ℓ g a = some (n, s, τ') ∧
      ∃ i, decisive enc dec (table len enc dec x ℓ g) n s τ' = some i ∧ n i = (e, d) ∧
        s i = chainVal dec x ℓ e d := by
    unfold decSel at hdec
    rcases hr : outcome len enc dec secrets allowed adm ht x ℓ g a with _ | ⟨n, s, τ'⟩
    · rw [hr] at hdec
      simp at hdec
    · rw [hr] at hdec
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hdec
      obtain ⟨i, hi, hn, hs⟩ := hdec
      exact ⟨n, s, τ', rfl, i, hi, hn, hs⟩
  obtain ⟨n, s, τ', hrun, i, hi, hn, hs⟩ := hout
  have hGen : Genuine len (chainVal dec x ℓ) (Requests.empty : Requests (Sel E) B t) :=
    fun j m r hj => by simp [Requests.empty] at hj
  have hrun' : run (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g)
      (x, pkOf len enc dec (table len enc dec x ℓ g) x) a Requests.empty = some (n, s, τ') :=
    hrun
  have hG' := genuine_run len enc dec secrets allowed adm ht henc hD' hL g _ a _ hrun' hGen
  have hno := no_request len enc dec henc hD' hL g hG' hi hn hs hd
  have hex : ∃ k, d = k ∨ enc e k (chainVal dec x ℓ e k) ∈
      queries (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g)
        (x, pkOf len enc dec (table len enc dec x ℓ g) x) a Requests.empty :=
    ⟨d, Or.inl rfl⟩
  have hd₀ : Nat.find hex ≤ d := Nat.find_min' hex (Or.inl rfl)
  refine ⟨e, Nat.find hex, Finset.mem_range.mpr (by omega), ?_⟩
  refine lockstep len enc dec secrets allowed adm ht henc hD' hL g _ e hd₀ hd a Requests.empty
    n s τ' hrun' hGen ⟨i, hi, hn, hs⟩ hno (Nat.find_spec hex) ?_
  intro h1 hmem
  exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) (Or.inr hmem)

end lock

/-! ## Guessing the coordinate -/

section prob
variable {B D Y : Type} {E t L : ℕ}

/-- At most `|P|` elements `a` have their image `φ a` in the list `P`, as `φ` is injective. -/
theorem length_cands {A : Type} [Fintype A] [DecidableEq D] {φ : A → D}
    (hφ : Function.Injective φ) (P : List D) :
    (Finset.univ.filter fun a => φ a ∈ P).toList.length ≤ P.length := by
  rw [Finset.length_toList]
  calc _ ≤ P.toFinset.card :=
        Finset.card_le_card_of_injOn φ (fun a ha => by simpa using (Finset.mem_filter.mp ha).2)
          hφ.injOn
    _ ≤ P.length := List.toFinset_card_le P

/-- A guess among at most `m` candidates, drawn after the candidates. -/
theorem late_guess [Fintype Y] [SampleableType Y] {β : Type} (R : ProbComp β) (f : β → List Y)
    (m : ℕ) (hf : ∀ r ∈ support R, (f r).length ≤ m) :
    prEvent ($ᵗ Y >>= fun w => (fun r => w ∈ f r) <$> R) ≤ (m : ℝ≥0∞) / Fintype.card Y := by
  have h1 : ($ᵗ Y >>= fun w => (fun r => w ∈ f r) <$> R) =
      ($ᵗ Y >>= fun w => R >>= fun r => pure (w ∈ f r)) := by
    simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [h1, prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun r hr => ?_
  have h2 : prEvent ($ᵗ Y >>= fun w => pure (w ∈ f r)) ≤
      ((f r).length : ℝ≥0∞) / Fintype.card Y := by
    have h := SampleableType.prEvent_uniformSample_exists_eq_le (α := Y)
      (fun i : Fin (f r).length => (f r).get i)
    refine le_trans (le_of_eq (congrArg prEvent (bind_pure_comp (fun w => w ∈ f r) ($ᵗ Y))))
      (le_trans (prEvent_mono ($ᵗ Y) (fun w => w ∈ f r) (fun w => ∃ i, (f r).get i = w) ?_) h)
    intro w hw
    exact List.mem_iff_get.mp hw
  refine h2.trans ?_
  gcongr
  exact hf r hr

/-- Redrawing one link of a uniform table of links leaves it uniform. -/
theorem prEvent_resample_cell [SampleableType Y] (e : Fin E) (j : Fin L)
    (F : (Fin E → Fin L → Y) → ProbComp Prop) :
    prEvent ($ᵗ (Fin E → Fin L → Y) >>= F) =
      prEvent ($ᵗ Y >>= fun w => $ᵗ (Fin E → Fin L → Y) >>= fun ℓ =>
        F (Function.update ℓ e (Function.update (ℓ e) j w))) := by
  have hrow : ∀ F' : (Fin E → Fin L → Y) → ProbComp Prop,
      prEvent ($ᵗ (Fin E → Fin L → Y) >>= F') = prEvent ($ᵗ (Fin L → Y) >>= fun r =>
        $ᵗ (Fin E → Fin L → Y) >>= fun ℓ => F' (Function.update ℓ e r)) := by
    intro F'
    rw [prEvent_uniformSample_bind_congr
      (instSampleableTypeFinFunc : SampleableType (Fin E → Fin L → Y)) instSampleableTypePiFintype,
      CommitReveal.prEvent_resample e F']
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun r => ?_
    exact prEvent_uniformSample_bind_congr instSampleableTypePiFintype
      instSampleableTypeFinFunc _
  rw [hrow F]
  rw [prEvent_uniformSample_bind_congr (instSampleableTypeFinFunc : SampleableType (Fin L → Y))
    instSampleableTypePiFintype, CommitReveal.prEvent_resample j]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun w => ?_
  have h := (hrow (fun ℓ => F (Function.update ℓ e (Function.update (ℓ e) j w)))).symm
  simp only [Function.update_idem, Function.update_self] at h
  exact (prEvent_uniformSample_bind_congr instSampleableTypePiFintype
    instSampleableTypeFinFunc _).trans h

/-- A guess at the link `ℓ e j`, named among at most `m` points that do not depend on it, as
    the image `φ (ℓ e j)` for an injective `φ`: probability at most `m / |Y|`. -/
theorem coord_succ_le [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y]
    (secrets : ProbComp (Fin E → B)) (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (tops : (Fin E → B) → (Fin E → Fin L → Y) → Fin E → B) (e : Fin E) (j : Fin L) (φ : Y → D)
    (hφ : Function.Injective φ)
    (S : (Fin E → B) → (Fin E → Fin L → Y) → (D → Y) → Tree D Y (Sel E) B t → List D) (m : ℕ)
    (htops : ∀ x ℓ w, tops x (Function.update ℓ e (Function.update (ℓ e) j w)) = tops x ℓ)
    (hS : ∀ x ℓ g a w, S x (Function.update ℓ e (Function.update (ℓ e) j w)) g a = S x ℓ g a)
    (hlen : ∀ x ℓ g a, a ∈ support (adv (tops x ℓ)) → (S x ℓ g a).length ≤ m) :
    Pr{let x ← secrets
       let ℓ ← $ᵗ (Fin E → Fin L → Y)
       let g ← $ᵗ (D → Y)
       let a ← adv (tops x ℓ)}[φ (ℓ e j) ∈ S x ℓ g a] ≤ (m : ℝ≥0∞) / Fintype.card Y := by
  refine CommitReveal.prEvent_bind_le secrets _ fun x _ => ?_
  rw [prEvent_resample_cell e j]
  simp only [Function.update_self, htops, hS]
  have h := late_guess (Y := Y) (do
      let ℓ ← $ᵗ (Fin E → Fin L → Y)
      let g ← $ᵗ (D → Y)
      let a ← adv (tops x ℓ)
      return (ℓ, g, a))
    (fun r => (Finset.univ.filter fun w => φ w ∈ S x r.1 r.2.1 r.2.2).toList) m (by
    intro r hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨ℓ, _, hr⟩ := hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨g, _, hr⟩ := hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨a, ha, hr⟩ := hr
    simp only [support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
    exact (length_cands hφ _).trans (hlen x ℓ g a ha))
  simp only [prEvent_norm, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and] at h ⊢
  exact h

/-- A guess at the secret `x e`, named among at most `m` points that do not depend on it, as
    the image `φ (x e)` for an injective `φ`: probability at most `m · ε`. -/
theorem coord_zero_le [Fintype B] [Fintype D] [DecidableEq D] [SampleableType Y]
    (secrets : ProbComp (Fin E → B)) (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (tops : (Fin E → B) → (Fin E → Fin L → Y) → Fin E → B) (e : Fin E) (φ : B → D)
    (hφ : Function.Injective φ)
    (S : (Fin E → B) → (Fin E → Fin L → Y) → (D → Y) → Tree D Y (Sel E) B t → List D) (m : ℕ)
    (htops : ∀ x ℓ w, tops (Function.update x e w) ℓ = tops x ℓ)
    (hS : ∀ x ℓ g a w, S (Function.update x e w) ℓ g a = S x ℓ g a)
    (hlen : ∀ x ℓ g a, a ∈ support (adv (tops x ℓ)) → (S x ℓ g a).length ≤ m) :
    Pr{let x ← secrets
       let ℓ ← $ᵗ (Fin E → Fin L → Y)
       let g ← $ᵗ (D → Y)
       let a ← adv (tops x ℓ)}[φ (x e) ∈ S x ℓ g a] ≤ (m : ℝ≥0∞) * ε := by
  let G : (Fin E → B) → ProbComp (List B) := fun x => do
    let ℓ ← $ᵗ (Fin E → Fin L → Y)
    let g ← $ᵗ (D → Y)
    let a ← adv (tops x ℓ)
    return (Finset.univ.filter fun b => φ b ∈ S x ℓ g a).toList
  have hinv : ∀ e', e' = e ∨ e' ∈ (∅ : Finset (Fin E)) →
      ∀ f w, G (Function.update f e' w) = G f := by
    intro e' he' f w
    have he'' : e' = e := by simpa using he'
    subst he''
    simp only [G, htops, hS]
  have hlen' : ∀ f, ∀ Ls ∈ support (G f), Ls.length ≤ m := by
    intro f Ls hLs
    simp only [G] at hLs
    rw [mem_support_bind_iff] at hLs
    obtain ⟨ℓ, _, hLs⟩ := hLs
    rw [mem_support_bind_iff] at hLs
    obtain ⟨g, _, hLs⟩ := hLs
    rw [mem_support_bind_iff] at hLs
    obtain ⟨a, ha, hLs⟩ := hLs
    simp only [support_pure, Set.mem_singleton_iff] at hLs
    rw [hLs]
    exact (length_cands hφ _).trans (hlen f ℓ g a ha)
  have h := CommitReveal.guess_class_le secrets ε hε e ∅ (Finset.notMem_empty e) G m hinv hlen'
  simp only [Finset.card_empty, zero_add, pow_one] at h
  refine le_trans (le_of_eq ?_) h
  simp only [G, prEvent_norm, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ]

theorem sum_range_ite_le (n : ℕ) (a b : ℝ≥0∞) :
    ∑ d ∈ Finset.range n, (if d = 0 then a else b) ≤ a + ((n - 1 : ℕ) : ℝ≥0∞) * b := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, ite_true, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.add_sub_cancel]
    rw [add_comm]

section game
variable [Fintype B] [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)

omit [Fintype B] [Fintype Y] [DecidableEq B] in
/-- With distinct chain values the adversary is handed the chain values as commitments. -/
theorem ideal_le_tops (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (hL : ∀ e, len e ≤ L) (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (P : (Fin E → B) → (Fin E → Fin L → Y) → (D → Y) → Tree D Y (Sel E) B t → Prop) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
      P w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      Pr{let x ← secrets
         let ℓ ← $ᵗ (Fin E → Fin L → Y)
         let g ← $ᵗ (D → Y)
         let a ← adv (fun e => chainVal dec x ℓ e (len e))}[P x ℓ g a] := by
  simp only [idealGame, prEvent_norm]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun ℓ _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun g _ => ?_
  by_cases hD : Distinct len dec x ℓ
  · have hp : pkOf len enc dec (table len enc dec x ℓ g) x =
        fun e => chainVal dec x ℓ e (len e) :=
      pkOf_table len dec henc (Distinct.low len dec hD) hL g
    rw [hp]
    exact prEvent_mono _ _ _ fun a ha => ha.2
  · exact (prEvent_eq_zero_of_forall_not _ _ fun a h => hD h.1).le.trans zero_le

omit [Fintype Y] [DecidableEq B] in
/-- The simulator for `(e, 0)` lists the point of the secret `x e` with probability at most
    `(Q+1)·ε`. -/
theorem coord0_le (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (hL : ∀ e, len e ≤ L) (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (e : Fin E) (he : 0 < len e) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
      enc e 0 (chainVal dec w.1 w.2.1 e 0) ∈ simProbes len enc dec allowed
        (chainVal dec w.1 w.2.1) w.2.1 w.2.2.1 e 0 w.2.2.2 Requests.empty] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ε := by
  refine (ideal_le_tops len enc dec secrets henc hL adv (fun x ℓ g a =>
    enc e 0 (chainVal dec x ℓ e 0) ∈
      simProbes len enc dec allowed (chainVal dec x ℓ) ℓ g e 0 a Requests.empty)).trans ?_
  refine coord_zero_le secrets ε hε adv (fun x ℓ e' => chainVal dec x ℓ e' (len e')) e (enc e 0)
    (fun b b' h => henc e 0 b e 0 b' h)
    (fun x ℓ g a => simProbes len enc dec allowed (chainVal dec x ℓ) ℓ g e 0 a Requests.empty)
    (Q + 1) ?_ ?_ ?_
  · intro x ℓ w
    funext e'
    exact chainVal_update_x dec (hL e') fun h => by
      obtain ⟨rfl, h0⟩ := h
      omega
  · intro x ℓ g a w
    exact simProbes_congr len enc dec allowed g e 0 he
      (fun e' k hk hne => chainVal_update_x dec (hk.trans (hL e')) hne) (fun _ _ _ => rfl) a _
  · intro x ℓ g a ha
    exact simProbes_length len enc dec allowed _ _ g e 0 a _ Q (hQ _ a ha)

omit [Fintype B] [DecidableEq B] in
/-- The simulator for `(e, j + 1)` lists the point of the chain value `dec e j (ℓ e j)` with
    probability at most `(Q+1)/|Y|`. -/
theorem coordS_le (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k))
    (hL : ∀ e, len e ≤ L) (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (e : Fin E) {j : ℕ} (hj : j + 1 < len e) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
      enc e (j + 1) (chainVal dec w.1 w.2.1 e (j + 1)) ∈ simProbes len enc dec allowed
        (chainVal dec w.1 w.2.1) w.2.1 w.2.2.1 e (j + 1) w.2.2.2 Requests.empty] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  have hjL : j < L := by have := hL e; omega
  refine (ideal_le_tops len enc dec secrets henc hL adv (fun x ℓ g a =>
    enc e (j + 1) (chainVal dec x ℓ e (j + 1)) ∈
      simProbes len enc dec allowed (chainVal dec x ℓ) ℓ g e (j + 1) a Requests.empty)).trans ?_
  have h := coord_succ_le secrets adv (fun x ℓ e' => chainVal dec x ℓ e' (len e')) e ⟨j, hjL⟩
    (fun w => enc e (j + 1) (dec e j w))
    (fun w w' hw => hinj e j hj (henc _ _ _ _ _ _ hw))
    (fun x ℓ g a => simProbes len enc dec allowed (chainVal dec x ℓ) ℓ g e (j + 1) a
      Requests.empty) (Q + 1) ?_ ?_ ?_
  · simpa only [chainVal_succ dec _ _ e hjL] using h
  · intro x ℓ w
    funext e'
    exact chainVal_update_ℓ dec (hL e') fun h => by
      obtain ⟨rfl, h0⟩ := h
      have h0' : len e' = j + 1 := h0
      omega
  · intro x ℓ g a w
    refine simProbes_congr len enc dec allowed g e (j + 1) hj ?_ ?_ a _
    · exact fun e' k hk hne => chainVal_update_ℓ dec (hk.trans (hL e')) hne
    · exact fun e' k hne => update_ℓ_apply fun h => hne ⟨h.1, by rw [h.2]⟩
  · intro x ℓ g a ha
    exact simProbes_length len enc dec allowed _ _ g e (j + 1) a _ Q (hQ _ a ha)

end game

end prob

end Guess

variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B)

variable [Fintype B] [Fintype D] [DecidableEq D] [Fintype Y] [SampleableType Y] [DecidableEq B]
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- In the ideal game with distinct chain values, the decisive opening is the
    undisclosed chain value of its own selection with probability at most
    `(Q+1)·(E·ε + E''/|Y|)`, `E'' = ∑ e, (len e - 1)`. -/
theorem guessHit_le (hL : ∀ e, len e ≤ L)
    (henc : ∀ e k b e' k' b', enc e k b = enc e' k' b' → b = b')
    (hinj : ∀ e k, k + 1 < len e → Function.Injective (dec e k)) (ε : ℝ≥0∞)
    (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
      GuessHit len enc dec secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) *
        ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card Y) := by
  classical
  have hcoord : ∀ e, ∀ d₀ ∈ Finset.range (len e),
      Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
        enc e d₀ (chainVal dec w.1 w.2.1 e d₀) ∈ Guess.simProbes len enc dec allowed
          (chainVal dec w.1 w.2.1) w.2.1 w.2.2.1 e d₀ w.2.2.2 Requests.empty] ≤
      if d₀ = 0 then ((Q + 1 : ℕ) : ℝ≥0∞) * ε else ((Q + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y := by
    intro e d₀ hd₀
    have hd₀' := Finset.mem_range.mp hd₀
    rcases d₀ with _ | j
    · simpa using Guess.coord0_le len enc dec secrets allowed henc hL ε hε adv Q hQ e hd₀'
    · simpa using Guess.coordS_le len enc dec secrets allowed henc hinj hL adv Q hQ e hd₀'
  calc _ ≤ Pr{let w ← idealGame (L := L) len enc dec secrets adv}[∃ e, ∃ d₀ ∈ Finset.range (len e),
          Distinct len dec w.1 w.2.1 ∧ enc e d₀ (chainVal dec w.1 w.2.1 e d₀) ∈
            Guess.simProbes len enc dec allowed (chainVal dec w.1 w.2.1) w.2.1 w.2.2.1 e d₀
              w.2.2.2 Requests.empty] := by
        refine prEvent_mono _ _ _ fun w ⟨hD, hG⟩ => ?_
        obtain ⟨e, d₀, hd₀, h⟩ := Guess.cover len enc dec secrets allowed adm ht henc hD hL _ _ hG
        exact ⟨e, d₀, hd₀, hD, h⟩
    _ ≤ ∑ e, ∑ d₀ ∈ Finset.range (len e),
          Pr{let w ← idealGame (L := L) len enc dec secrets adv}[Distinct len dec w.1 w.2.1 ∧
            enc e d₀ (chainVal dec w.1 w.2.1 e d₀) ∈ Guess.simProbes len enc dec allowed
              (chainVal dec w.1 w.2.1) w.2.1 w.2.2.1 e d₀ w.2.2.2 Requests.empty] :=
        (prEvent_exists_le _ _).trans
          (Finset.sum_le_sum fun e _ => prEvent_exists_finset_le _ _ _)
    _ ≤ ∑ e, ∑ d₀ ∈ Finset.range (len e), (if d₀ = 0 then ((Q + 1 : ℕ) : ℝ≥0∞) * ε else
          ((Q + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d₀ hd₀ => hcoord e d₀ hd₀
    _ ≤ ∑ e, (((Q + 1 : ℕ) : ℝ≥0∞) * ε + ((len e - 1 : ℕ) : ℝ≥0∞) *
          (((Q + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y)) :=
        Finset.sum_le_sum fun e _ => Guess.sum_range_ite_le _ _ _
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum, div_eq_mul_inv]
        ring

end Introspection.Malleable.Chain
