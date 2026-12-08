import Introspection.Malleable.Chain.Basic

/-! Proposition 1 for hash chains, step 1: facts about chain values and the simulator
    `simProbes` (`simTable_eq_table`, `walk_simTable`, `simProbes_congr`, `simProbes_length`).
    Used by `Guess.lean`. -/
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

end Guess
end Introspection.Malleable.Chain
