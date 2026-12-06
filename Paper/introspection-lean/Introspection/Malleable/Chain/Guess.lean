import Introspection.Malleable.Chain.Program

/-! Proposition 1 for hash chains: naming a chain value that was not disclosed.

    `guessHit_le`: in the ideal game with distinct chain values, the decisive
    opening is the chain value of its own selection `(e, d)`, `d < len e`, with
    probability at most `(Q+1)·(E·ε + E''/|X|)`, where `ε` bounds the guessing
    probability of each secret given the others and `E'' = ∑ e, (len e - 1)`
    counts the links below the commitments, which are uniform.

    Proof. With distinct chain values the oracle follows the chains, so every reply
    is a chain value and no request for entry `e` at a depth `≤ d` was answered
    (the decisive opening would follow). Let `d₀ ≤ d` be the least depth of chain
    `e` whose value the run names, that is, queries or outputs as the decisive
    opening (`d` itself qualifies). The run never queries `chainVal e (d₀ - 1)`.

    The simulator `simProbes e d₀` replays the run. It answers a query with
    `simTable`, the oracle without the two programmed pairs that mention
    `chainVal e d₀`, answers a request with the chain value, stops at a request
    for `(e, d₀)`, and ends with the first output component of valid depth that
    does not follow from the answered requests. It lists its queries and that
    component. Until `chainVal e d₀` is named the simulator and the run agree
    (`lockstep`), so `chainVal e d₀` is among its at most `Q + 1` candidates
    (`cover`), and the simulator does not depend on the coordinate that holds
    `chainVal e d₀` (`simProbes_congr`). The coordinate is the secret `x e` if
    `d₀ = 0`, which the guessing lemma bounds by `(Q+1)·ε` (`coord_zero_le`), and
    the uniform link `ℓ e (d₀ - 1)` otherwise, which a redraw bounds by `(Q+1)/|X|`
    (`coord_succ_le`). A union bound over the coordinates `(e, d₀)`, `d₀ < len e`,
    gives the claim. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Guess

/-! ## Facts about lists and chain values -/

section lists
variable {X : Type} {t : ℕ}

theorem find?_finRange_eq_some_iff (p : Fin t → Bool) (i : Fin t) :
    (List.finRange t).find? p = some i ↔ p i = true ∧ ∀ j : Fin t, j < i → p j = false := by
  rw [← Fin.find?_eq_find?_finRange, Fin.find?_eq_some_iff]

end lists

section chains
variable {X : Type} {E L : ℕ}

theorem chainVal_succ (x : Fin E → X) (ℓ : Fin E → Fin L → X) (e : Fin E) {j : ℕ}
    (hj : j < L) : chainVal x ℓ e (j + 1) = ℓ e ⟨j, hj⟩ := by
  simp [chainVal, hj]

/-- Changing the secret `x e` changes no chain value but `chainVal x ℓ e 0`. -/
theorem chainVal_update_x {x : Fin E → X} {ℓ : Fin E → Fin L → X} {e e' : Fin E}
    {k : ℕ} {w : X} (hk : k ≤ L) (hne : ¬ (e' = e ∧ k = 0)) :
    chainVal (Function.update x e w) ℓ e' k = chainVal x ℓ e' k := by
  cases k with
  | zero =>
    simp only [chainVal]
    rw [Function.update_of_ne]
    exact fun h => hne ⟨h, rfl⟩
  | succ k => simp [chainVal, show k < L by omega]

/-- Changing the link `ℓ e j` changes no chain value but `chainVal x ℓ e (j + 1)`. -/
theorem chainVal_update_ℓ {x : Fin E → X} {ℓ : Fin E → Fin L → X} {e e' : Fin E}
    {j : Fin L} {k : ℕ} {w : X} (hk : k ≤ L) (hne : ¬ (e' = e ∧ k = j.val + 1)) :
    chainVal x (Function.update ℓ e (Function.update (ℓ e) j w)) e' k = chainVal x ℓ e' k := by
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

/-- Hashing along a chain, where the oracle `T` follows the chain. -/
theorem iterate_chain {T : X → X} {cv : Fin E → ℕ → X} {e : Fin E} {k : ℕ} :
    ∀ {m : ℕ}, (∀ q < m, T (cv e (k + q)) = cv e (k + q + 1)) →
      T^[m] (cv e k) = cv e (k + m)
  | 0, _ => rfl
  | m + 1, h => by
    rw [Function.iterate_succ_apply', iterate_chain fun q hq => h q (by omega), h m (by omega)]
    rfl

end chains

section decisive
variable {X : Type} {E t : ℕ}

theorem decisive_eq_some_iff {H : X → X} {n : Fin t → Sel E} {s : Fin t → X}
    {τ : Requests (Sel E) X t} {i : Fin t} :
    decisive H n s τ = some i ↔
      ¬ Follows H τ (n i) (s i) ∧ ∀ j : Fin t, j < i → Follows H τ (n j) (s j) := by
  classical
  unfold decisive
  rw [find?_finRange_eq_some_iff]
  simp

end decisive

/-! ## The simulator -/

section sim
variable {X : Type} {E t : ℕ} [DecidableEq X] (len : Fin E → ℕ)

/-- The programmed pairs of the chain values `cv`, without the pairs `(e, d₀ - 1)` and `(e, d₀)`,
    which are the pairs that mention the value `cv e d₀`. -/
def simPairs (cv : Fin E → ℕ → X) (e : Fin E) (d₀ : ℕ) : List (X × X) :=
  (List.finRange E).flatMap fun e' =>
    ((List.range (len e')).filter fun k => !decide (e' = e ∧ (k = d₀ ∨ k + 1 = d₀))).map
      fun k => (cv e' k, cv e' (k + 1))

omit [DecidableEq X] in
theorem mem_simPairs {cv : Fin E → ℕ → X} {e : Fin E} {d₀ : ℕ} {p : X × X} :
    p ∈ simPairs len cv e d₀ ↔ ∃ e' k, k < len e' ∧ ¬ (e' = e ∧ (k = d₀ ∨ k + 1 = d₀)) ∧
      p = (cv e' k, cv e' (k + 1)) := by
  simp only [simPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨e', k, ⟨hk, hr⟩, rfl⟩
    exact ⟨e', k, hk, hr, rfl⟩
  · rintro ⟨e', k, hk, hr, rfl⟩
    exact ⟨e', k, ⟨hk, hr⟩, rfl⟩

omit [DecidableEq X] in
/-- The pairs `simPairs` depend on the chain values `cv` only away from `(e, d₀)`. -/
theorem simPairs_congr {cv cv' : Fin E → ℕ → X} {e : Fin E} {d₀ : ℕ}
    (hcv : ∀ e' k, k ≤ len e' → ¬ (e' = e ∧ k = d₀) → cv e' k = cv' e' k) :
    simPairs len cv e d₀ = simPairs len cv' e d₀ := by
  unfold simPairs
  refine List.flatMap_congr fun e' _ => List.map_congr_left fun k hk => ?_
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hk
  obtain ⟨hk1, hk2⟩ := hk
  rw [hcv e' k hk1.le (fun h => hk2 ⟨h.1, Or.inl h.2⟩),
    hcv e' (k + 1) hk1 (fun h => hk2 ⟨h.1, Or.inr h.2⟩)]

/-- The oracle of the simulator: the table of `simPairs`, `g` elsewhere. -/
def simTable (cv : Fin E → ℕ → X) (g : X → X) (e : Fin E) (d₀ : ℕ) : X → X :=
  fun y => ((simPairs len cv e d₀).lookup y).getD (g y)

/-- With distinct chain values the simulator's oracle is the oracle of the ideal game,
    except at `chainVal e (d₀ - 1)` and `chainVal e d₀`. -/
theorem simTable_eq_table {L : ℕ} {x : Fin E → X} {ℓ : Fin E → Fin L → X}
    (hD : Distinct len x ℓ) (g : X → X) (e : Fin E) (d₀ : ℕ)
    {y : X} (h1 : y ≠ chainVal x ℓ e d₀) (h2 : 1 ≤ d₀ → y ≠ chainVal x ℓ e (d₀ - 1)) :
    simTable len (chainVal x ℓ) g e d₀ y = table len x ℓ g y := by
  by_cases hp : Programmed len x ℓ y
  · obtain ⟨e', k, hk, rfl⟩ := hp
    rw [table_chainVal len hD g hk]
    have hret : ¬ (e' = e ∧ (k = d₀ ∨ k + 1 = d₀)) := by
      rintro ⟨rfl, hk' | hk'⟩
      · exact h1 (by rw [hk'])
      · have h0 : 1 ≤ d₀ := by omega
        refine h2 h0 ?_
        have : k = d₀ - 1 := by omega
        rw [this]
    have hmem : (chainVal x ℓ e' k, chainVal x ℓ e' (k + 1)) ∈
        simPairs len (chainVal x ℓ) e d₀ :=
      (mem_simPairs len).mpr ⟨e', k, hk, hret, rfl⟩
    unfold simTable
    rw [lookup_eq_some_of_unique hmem]
    · rfl
    · intro q hq hq1
      obtain ⟨e'', k'', hk'', _, rfl⟩ := (mem_simPairs len).mp hq
      obtain ⟨rfl, rfl⟩ := hD e'' k'' e' k hk''.le hk.le hq1
      rfl
  · rw [table_of_not_programmed len x ℓ g hp]
    unfold simTable
    have : (simPairs len (chainVal x ℓ) e d₀).lookup y = none := by
      rw [List.lookup_eq_none_iff]
      intro q hq
      obtain ⟨e'', k'', hk'', _, rfl⟩ := (mem_simPairs len).mp hq
      simp only [bne_iff_ne, ne_eq]
      intro h
      exact hp ⟨e'', k'', hk'', h.symm⟩
    simp [this]

open Classical in
/-- The first output component of valid depth whose opening does not follow from the
    requests `τ`. -/
noncomputable def simDecisive (tab : X → X) (n : Fin t → Sel E) (s : Fin t → X)
    (τ : Requests (Sel E) X t) : Option (Fin t) :=
  (List.finRange t).find? fun i =>
    decide ((n i).2 < len (n i).1) && !decide (Follows tab τ (n i) (s i))

omit [DecidableEq X] in
theorem simDecisive_eq_some {tab : X → X} {n : Fin t → Sel E} {s : Fin t → X}
    {τ : Requests (Sel E) X t} {i : Fin t} (hi : (n i).2 < len (n i).1)
    (hf : ¬ Follows tab τ (n i) (s i))
    (hj : ∀ j : Fin t, j < i → ¬ (n j).2 < len (n j).1 ∨ Follows tab τ (n j) (s j)) :
    simDecisive len tab n s τ = some i := by
  classical
  unfold simDecisive
  rw [find?_finRange_eq_some_iff]
  refine ⟨by simp [hi, hf], fun j hlt => ?_⟩
  rcases hj j hlt with h | h <;> simp [h]

/-- The simulator for the coordinate `(e, d₀)`, run on the tree `a` from the answered requests
    `τ`, with the chain values `cv` and the background table `g`. It lists the points the
    run queries, answered with `simTable`, then the decisive opening. It answers a request
    with the chain value and stops at a request for `(e, d₀)`. -/
noncomputable def simProbes (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (cv : Fin E → ℕ → X) (g : X → X) (e : Fin E) (d₀ : ℕ) :
    Tree X X (Sel E) X t → Requests (Sel E) X t → List X
  | .done n s, τ => ((simDecisive len (simTable len cv g e d₀) n s τ).map s).toList
  | .query y next, τ => y :: simProbes allowed cv g e d₀ (next (simTable len cv g e d₀ y)) τ
  | .request i n next, τ =>
    if (τ i).isNone && allowed τ.asked i n then
      if n = (e, d₀) then []
      else simProbes allowed cv g e d₀ (next (cv n.1 (min n.2 (len n.1))))
        (Function.update τ i (some (n, cv n.1 (min n.2 (len n.1)))))
    else []

section simlemmas
variable (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)

/-- The simulator does not depend on the chain value at the coordinate `(e, d₀)`. -/
theorem simProbes_congr {cv cv' : Fin E → ℕ → X} (g : X → X) (e : Fin E) (d₀ : ℕ)
    (hd₀ : d₀ < len e)
    (hcv : ∀ e' k, k ≤ len e' → ¬ (e' = e ∧ k = d₀) → cv e' k = cv' e' k)
    (a : Tree X X (Sel E) X t) (τ : Requests (Sel E) X t) :
    simProbes len allowed cv g e d₀ a τ = simProbes len allowed cv' g e d₀ a τ := by
  have hT : simTable len cv g e d₀ = simTable len cv' g e d₀ := by
    unfold simTable
    rw [simPairs_congr len hcv]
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
theorem simProbes_length (cv : Fin E → ℕ → X) (g : X → X) (e : Fin E) (d₀ : ℕ)
    (a : Tree X X (Sel E) X t) (τ : Requests (Sel E) X t) (q : ℕ) (hq : a.Within q) :
    (simProbes len allowed cv g e d₀ a τ).length ≤ q + 1 := by
  induction a generalizing τ q with
  | done n s =>
    rw [simProbes]
    cases simDecisive len (simTable len cv g e d₀) n s τ <;> simp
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

/-! ## The real run -/

section runs
variable {V K P N S : Type}

omit [DecidableEq X] in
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

/-- Every reply in `τ` is the chain value of its request. -/
def Genuine (cv : Fin E → ℕ → X) (τ : Requests (Sel E) X t) : Prop :=
  ∀ j n r, τ j = some (n, r) → r = cv n.1 (min n.2 (len n.1))

section lock
variable {L : ℕ}

/-- No request for the entry `e` at a depth `≤ d` was answered: the decisive opening
    `chainVal e d` would follow from it. -/
theorem no_request {x : Fin E → X} {ℓ : Fin E → Fin L → X} (hD : Distinct len x ℓ) (g : X → X)
    {τ : Requests (Sel E) X t} (hG : Genuine len (chainVal x ℓ) τ) {n : Fin t → Sel E}
    {s : Fin t → X} {i : Fin t} {e : Fin E} {d : ℕ}
    (hdec : decisive (table len x ℓ g) n s τ = some i) (hn : n i = (e, d))
    (hs : s i = chainVal x ℓ e d) (hd : d < len e) :
    ∀ j d' r, τ j = some ((e, d'), r) → d < d' := by
  intro j d' r hj
  by_contra hlt
  have hle : d' ≤ d := not_lt.mp hlt
  refine (decisive_eq_some_iff.mp hdec).1 ⟨j, d', r, ?_, ?_, ?_⟩
  · rw [hn]; exact hj
  · rw [hn]; exact hle
  · have hr : r = chainVal x ℓ e d' := by
      have := hG j _ r hj
      simpa only [min_eq_left (show d' ≤ len e by omega)] using this
    rw [hn, hs, hr]
    have := iterate_chain (T := table len x ℓ g) (cv := chainVal x ℓ) (e := e) (k := d')
      (m := d - d') (fun q hq => table_chainVal len hD g (by omega))
    rw [this]
    congr 1
    omega

/-- An output component of valid depth that follows from the requests under the oracle of the
    ideal game also follows under the oracle of the simulator, since the requests on the entry
    `e` are deeper than `d₀`. -/
theorem follows_sim {x : Fin E → X} {ℓ : Fin E → Fin L → X} (hD : Distinct len x ℓ) (g : X → X)
    {e : Fin E} {d₀ d : ℕ} (hd₀ : d₀ ≤ d) (hd : d < len e) {τ : Requests (Sel E) X t}
    (hG : Genuine len (chainVal x ℓ) τ)
    (hno : ∀ j d' r, τ j = some ((e, d'), r) → d < d') {n' : Sel E} {y : X}
    (hv : n'.2 < len n'.1) (hf : Follows (table len x ℓ g) τ n' y) :
    Follows (simTable len (chainVal x ℓ) g e d₀) τ n' y := by
  obtain ⟨j, d', r, hj, hle, hr⟩ := hf
  refine ⟨j, d', r, hj, hle, ?_⟩
  have hrr : r = chainVal x ℓ n'.1 d' := by
    have := hG j _ r hj
    simpa only [min_eq_left (show d' ≤ len n'.1 by omega)] using this
  have h1 : (table len x ℓ g)^[n'.2 - d'] r = chainVal x ℓ n'.1 (d' + (n'.2 - d')) := by
    rw [hrr]
    exact iterate_chain fun q hq => table_chainVal len hD g (by omega)
  have h2 : (simTable len (chainVal x ℓ) g e d₀)^[n'.2 - d'] r =
      chainVal x ℓ n'.1 (d' + (n'.2 - d')) := by
    rw [hrr]
    refine iterate_chain fun q hq => ?_
    have hq' : d' + q < len n'.1 := by omega
    have hbad : n'.1 = e → d < d' := fun h => hno j d' r (by rw [← h]; exact hj)
    rw [simTable_eq_table len hD g e d₀ ?_ ?_]
    · exact table_chainVal len hD g hq'
    · intro h
      obtain ⟨h1, h2⟩ := hD _ _ _ _ hq'.le (by omega) h
      have := hbad h1
      omega
    · intro h0 h
      obtain ⟨h1, h2⟩ := hD _ _ _ _ hq'.le (by omega) h
      have := hbad h1
      omega
  rw [h2, ← h1]
  exact hr

section scheme
variable (secrets : ProbComp (Fin E → X))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- Every reply of the run is the chain value of its request. -/
theorem genuine_run {x : Fin E → X} {ℓ : Fin E → Fin L → X}
    (hD : Distinct len x ℓ) (g : X → X) (p : Fin E → X) (a : Tree X X (Sel E) X t) :
    ∀ (τ : Requests (Sel E) X t) {n s τ'},
      run (scheme len secrets allowed adm ht) (table len x ℓ g) (x, p) a τ = some (n, s, τ') →
      Genuine len (chainVal x ℓ) τ → Genuine len (chainVal x ℓ) τ' := by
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
        exact iterate_table len hD g (min_le_right _ _)
      · rw [Function.update_of_ne hji] at hj
        exact hG j m r hj
    · cases h

/-- The real run and the simulator agree until `chainVal x ℓ e d₀` is named. The run ends in
    the decisive opening `chainVal x ℓ e d` of the selection `(e, d)`, `d₀ ≤ d < len e`;
    either `d = d₀`, or the run queries `chainVal x ℓ e d₀`; and it does not query
    `chainVal x ℓ e (d₀ - 1)`. Then the simulator lists `chainVal x ℓ e d₀`. -/
theorem lockstep {x : Fin E → X} {ℓ : Fin E → Fin L → X} (hD : Distinct len x ℓ) (g : X → X)
    (p : Fin E → X) (e : Fin E) {d₀ d : ℕ} (hd₀ : d₀ ≤ d) (hd : d < len e)
    (a : Tree X X (Sel E) X t) :
    ∀ (τ : Requests (Sel E) X t) (n : Fin t → Sel E) (s : Fin t → X) (τ' : Requests (Sel E) X t),
      run (scheme len secrets allowed adm ht) (table len x ℓ g) (x, p) a τ = some (n, s, τ') →
      Genuine len (chainVal x ℓ) τ →
      (∃ i, decisive (table len x ℓ g) n s τ' = some i ∧ n i = (e, d) ∧
        s i = chainVal x ℓ e d) →
      (∀ j d' r, τ' j = some ((e, d'), r) → d < d') →
      (d = d₀ ∨ chainVal x ℓ e d₀ ∈
        queries (scheme len secrets allowed adm ht) (table len x ℓ g) (x, p) a τ) →
      (1 ≤ d₀ → chainVal x ℓ e (d₀ - 1) ∉
        queries (scheme len secrets allowed adm ht) (table len x ℓ g) (x, p) a τ) →
      chainVal x ℓ e d₀ ∈ simProbes len allowed (chainVal x ℓ) g e d₀ a τ := by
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
    have hsd : simDecisive len (simTable len (chainVal x ℓ) g e d) n' s' τ = some i := by
      refine simDecisive_eq_some len (by rw [hn]; exact hd) ?_ ?_
      · rintro ⟨j, d', r, hj, hle, _⟩
        rw [hn] at hj hle
        exact absurd (hno j d' r hj) (not_lt.mpr hle)
      · intro j hj
        by_cases hv : (n' j).2 < len (n' j).1
        · exact Or.inr (follows_sim len hD g le_rfl hd hG hno hv
            ((decisive_eq_some_iff.mp hi).2 j hj))
        · exact Or.inl hv
    simp [simProbes, hsd, hs]
  | query y next ih =>
    intro τ n s τ' hrun hG hdec hno hnamed hP
    simp only [run] at hrun
    simp only [queries] at hnamed hP
    simp only [simProbes]
    by_cases hyu : y = chainVal x ℓ e d₀
    · rw [hyu]; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      have hyP : 1 ≤ d₀ → y ≠ chainVal x ℓ e (d₀ - 1) :=
        fun h0 hy => hP h0 (by rw [hy]; exact List.mem_cons_self)
      rw [simTable_eq_table len hD g e d₀ hyu hyP]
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
      have hsign : (scheme len secrets allowed adm ht).sign (table len x ℓ g) (x, p) i n' =
          chainVal x ℓ n'.1 (min n'.2 (len n'.1)) := iterate_table len hD g (min_le_right _ _)
      rw [hsign] at hrun
      have hle := run_le _ _ _ _ _ hrun
      have hτ' : τ' i = some (n', chainVal x ℓ n'.1 (min n'.2 (len n'.1))) :=
        hle i (n', chainVal x ℓ n'.1 (min n'.2 (len n'.1))) (by simp)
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
    some coordinate lists the chain value at that coordinate. The coordinate is `(e, d₀)`,
    where `d₀` is the least depth of chain `e` that the run names. -/
theorem cover {x : Fin E → X} {ℓ : Fin E → Fin L → X} (hD : Distinct len x ℓ) (g : X → X)
    (a : Tree X X (Sel E) X t) (hG : GuessHit len secrets allowed adm ht x ℓ g a) :
    ∃ e, ∃ d₀ ∈ Finset.range (len e),
      chainVal x ℓ e d₀ ∈ simProbes len allowed (chainVal x ℓ) g e d₀ a Requests.empty := by
  classical
  obtain ⟨e, d, hd, hdec⟩ := hG
  have hout : ∃ n s τ', outcome len secrets allowed adm ht x ℓ g a = some (n, s, τ') ∧
      ∃ i, decisive (table len x ℓ g) n s τ' = some i ∧ n i = (e, d) ∧
        s i = chainVal x ℓ e d := by
    unfold decSel at hdec
    rcases hr : outcome len secrets allowed adm ht x ℓ g a with _ | ⟨n, s, τ'⟩
    · rw [hr] at hdec
      simp at hdec
    · rw [hr] at hdec
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hdec
      obtain ⟨i, hi, hn, hs⟩ := hdec
      exact ⟨n, s, τ', rfl, i, hi, hn, hs⟩
  obtain ⟨n, s, τ', hrun, i, hi, hn, hs⟩ := hout
  have hGen : Genuine len (chainVal x ℓ) (Requests.empty : Requests (Sel E) X t) :=
    fun j m r hj => by simp [Requests.empty] at hj
  have hrun' : run (scheme len secrets allowed adm ht) (table len x ℓ g)
      (x, pkOf len (table len x ℓ g) x) a Requests.empty = some (n, s, τ') := hrun
  have hG' := genuine_run len secrets allowed adm ht hD g _ a _ hrun' hGen
  have hno := no_request len hD g hG' hi hn hs hd
  have hex : ∃ k, d = k ∨ chainVal x ℓ e k ∈ queries (scheme len secrets allowed adm ht)
      (table len x ℓ g) (x, pkOf len (table len x ℓ g) x) a Requests.empty := ⟨d, Or.inl rfl⟩
  have hd₀ : Nat.find hex ≤ d := Nat.find_min' hex (Or.inl rfl)
  refine ⟨e, Nat.find hex, Finset.mem_range.mpr (by omega), ?_⟩
  refine lockstep len secrets allowed adm ht hD g _ e hd₀ hd a Requests.empty n s τ' hrun' hGen
    ⟨i, hi, hn, hs⟩ hno (Nat.find_spec hex) ?_
  intro h1 hmem
  exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) (Or.inr hmem)

end scheme

end lock

end sim

/-! ## Guessing the coordinate -/

section prob
variable {X : Type} {E t L : ℕ} [Fintype X] [DecidableEq X] [SampleableType X]

omit [DecidableEq X] in
/-- A guess among at most `m` candidates, drawn after the candidates. -/
theorem late_guess {β : Type} (R : ProbComp β) (f : β → List X) (m : ℕ)
    (hf : ∀ r ∈ support R, (f r).length ≤ m) :
    prEvent ($ᵗ X >>= fun w => (fun r => w ∈ f r) <$> R) ≤ (m : ℝ≥0∞) / Fintype.card X := by
  have h1 : ($ᵗ X >>= fun w => (fun r => w ∈ f r) <$> R) =
      ($ᵗ X >>= fun w => R >>= fun r => pure (w ∈ f r)) := by
    simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [h1, prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun r hr => ?_
  have h2 : prEvent ($ᵗ X >>= fun w => pure (w ∈ f r)) ≤
      ((f r).length : ℝ≥0∞) / Fintype.card X := by
    have h := SampleableType.prEvent_uniformSample_exists_eq_le (α := X)
      (fun i : Fin (f r).length => (f r).get i)
    refine le_trans (le_of_eq (congrArg prEvent (bind_pure_comp (fun w => w ∈ f r) ($ᵗ X))))
      (le_trans (prEvent_mono ($ᵗ X) (fun w => w ∈ f r) (fun w => ∃ i, (f r).get i = w) ?_) h)
    intro w hw
    exact List.mem_iff_get.mp hw
  refine h2.trans ?_
  gcongr
  exact hf r hr

omit [Fintype X] [DecidableEq X] in
/-- Redrawing one link of a uniform table of links leaves it uniform. -/
theorem prEvent_resample_cell (e : Fin E) (j : Fin L)
    (F : (Fin E → Fin L → X) → ProbComp Prop) :
    prEvent ($ᵗ (Fin E → Fin L → X) >>= F) =
      prEvent ($ᵗ X >>= fun w => $ᵗ (Fin E → Fin L → X) >>= fun ℓ =>
        F (Function.update ℓ e (Function.update (ℓ e) j w))) := by
  have hrow : ∀ F' : (Fin E → Fin L → X) → ProbComp Prop,
      prEvent ($ᵗ (Fin E → Fin L → X) >>= F') = prEvent ($ᵗ (Fin L → X) >>= fun r =>
        $ᵗ (Fin E → Fin L → X) >>= fun ℓ => F' (Function.update ℓ e r)) := by
    intro F'
    rw [prEvent_uniformSample_bind_congr
      (instSampleableTypeFinFunc : SampleableType (Fin E → Fin L → X)) instSampleableTypePiFintype,
      CommitReveal.prEvent_resample e F']
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun r => ?_
    exact prEvent_uniformSample_bind_congr instSampleableTypePiFintype
      instSampleableTypeFinFunc _
  rw [hrow F]
  rw [prEvent_uniformSample_bind_congr (instSampleableTypeFinFunc : SampleableType (Fin L → X))
    instSampleableTypePiFintype, CommitReveal.prEvent_resample j]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun w => ?_
  have h := (hrow (fun ℓ => F (Function.update ℓ e (Function.update (ℓ e) j w)))).symm
  simp only [Function.update_idem, Function.update_self] at h
  exact (prEvent_uniformSample_bind_congr instSampleableTypePiFintype
    instSampleableTypeFinFunc _).trans h

omit [DecidableEq X] in
/-- A guess at the link `ℓ e j`, named among at most `m` candidates that do not depend on it:
    probability at most `m / |X|`. -/
theorem coord_succ_le (secrets : ProbComp (Fin E → X))
    (adv : Adversary X X (Fin E → X) (Sel E) X t)
    (tops : (Fin E → X) → (Fin E → Fin L → X) → Fin E → X) (e : Fin E) (j : Fin L)
    (S : (Fin E → X) → (Fin E → Fin L → X) → (X → X) → Tree X X (Sel E) X t → List X) (m : ℕ)
    (htops : ∀ x ℓ w, tops x (Function.update ℓ e (Function.update (ℓ e) j w)) = tops x ℓ)
    (hS : ∀ x ℓ g a w, S x (Function.update ℓ e (Function.update (ℓ e) j w)) g a = S x ℓ g a)
    (hlen : ∀ x ℓ g a, a ∈ support (adv (tops x ℓ)) → (S x ℓ g a).length ≤ m) :
    Pr{let x ← secrets
       let ℓ ← $ᵗ (Fin E → Fin L → X)
       let g ← $ᵗ (X → X)
       let a ← adv (tops x ℓ)}[ℓ e j ∈ S x ℓ g a] ≤ (m : ℝ≥0∞) / Fintype.card X := by
  refine CommitReveal.prEvent_bind_le secrets _ fun x _ => ?_
  rw [prEvent_resample_cell e j]
  simp only [Function.update_self, htops, hS]
  have h := late_guess (X := X) (do
      let ℓ ← $ᵗ (Fin E → Fin L → X)
      let g ← $ᵗ (X → X)
      let a ← adv (tops x ℓ)
      return (ℓ, g, a)) (fun r => S x r.1 r.2.1 r.2.2) m (by
    intro r hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨ℓ, _, hr⟩ := hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨g, _, hr⟩ := hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨a, ha, hr⟩ := hr
    simp only [support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
    exact hlen x ℓ g a ha)
  simp only [prEvent_norm] at h ⊢
  exact h

omit [DecidableEq X] in
/-- A guess at the secret `x e`, named among at most `m` candidates that do not depend on it:
    probability at most `m · ε`. -/
theorem coord_zero_le (secrets : ProbComp (Fin E → X)) (ε : ℝ≥0∞)
    (hε : CommitReveal.GuessBound secrets ε) (adv : Adversary X X (Fin E → X) (Sel E) X t)
    (tops : (Fin E → X) → (Fin E → Fin L → X) → Fin E → X) (e : Fin E)
    (S : (Fin E → X) → (Fin E → Fin L → X) → (X → X) → Tree X X (Sel E) X t → List X) (m : ℕ)
    (htops : ∀ x ℓ w, tops (Function.update x e w) ℓ = tops x ℓ)
    (hS : ∀ x ℓ g a w, S (Function.update x e w) ℓ g a = S x ℓ g a)
    (hlen : ∀ x ℓ g a, a ∈ support (adv (tops x ℓ)) → (S x ℓ g a).length ≤ m) :
    Pr{let x ← secrets
       let ℓ ← $ᵗ (Fin E → Fin L → X)
       let g ← $ᵗ (X → X)
       let a ← adv (tops x ℓ)}[x e ∈ S x ℓ g a] ≤ (m : ℝ≥0∞) * ε := by
  let G : (Fin E → X) → ProbComp (List X) := fun x => do
    let ℓ ← $ᵗ (Fin E → Fin L → X)
    let g ← $ᵗ (X → X)
    let a ← adv (tops x ℓ)
    return S x ℓ g a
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
    exact hlen f ℓ g a ha
  have h := CommitReveal.guess_class_le secrets ε hε e ∅ (Finset.notMem_empty e) G m hinv hlen'
  simp only [Finset.card_empty, zero_add, pow_one] at h
  refine le_trans (le_of_eq ?_) h
  simp only [G, prEvent_norm, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and]

omit [Fintype X] [SampleableType X] in
theorem sum_range_ite_le (n : ℕ) (A B : ℝ≥0∞) :
    ∑ d ∈ Finset.range n, (if d = 0 then A else B) ≤ A + ((n - 1 : ℕ) : ℝ≥0∞) * B := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, ite_true, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.add_sub_cancel]
    rw [add_comm]

section game
variable (len : Fin E → ℕ) (secrets : ProbComp (Fin E → X))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)

/-- With distinct chain values the adversary is handed the chain values as commitments. -/
theorem ideal_le_tops (adv : Adversary X X (Fin E → X) (Sel E) X t)
    (P : (Fin E → X) → (Fin E → Fin L → X) → (X → X) → Tree X X (Sel E) X t → Prop) :
    Pr{let w ← idealGame (L := L) len secrets adv}[Distinct len w.1 w.2.1 ∧
      P w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      Pr{let x ← secrets
         let ℓ ← $ᵗ (Fin E → Fin L → X)
         let g ← $ᵗ (X → X)
         let a ← adv (fun e => chainVal x ℓ e (len e))}[P x ℓ g a] := by
  simp only [idealGame, prEvent_norm]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun ℓ _ => ?_
  refine CommitReveal.prEvent_bind_mono _ _ _ fun g _ => ?_
  by_cases hD : Distinct len x ℓ
  · have hp : pkOf len (table len x ℓ g) x = fun e => chainVal x ℓ e (len e) :=
      funext fun e => iterate_table len hD g le_rfl
    rw [hp]
    exact prEvent_mono _ _ _ fun a ha => ha.2
  · exact (prEvent_eq_zero_of_forall_not _ _ fun a h => hD h.1).le.trans zero_le

/-- The simulator for `(e, 0)` names the secret `x e` with probability at most `(Q+1)·ε`. -/
theorem coord0_le (hL : ∀ e, len e ≤ L) (ε : ℝ≥0∞) (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary X X (Fin E → X) (Sel E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (e : Fin E) (he : 0 < len e) :
    Pr{let w ← idealGame (L := L) len secrets adv}[Distinct len w.1 w.2.1 ∧
      chainVal w.1 w.2.1 e 0 ∈ simProbes len allowed (chainVal w.1 w.2.1) w.2.2.1 e 0 w.2.2.2
        Requests.empty] ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * ε := by
  refine (ideal_le_tops len secrets adv (fun x ℓ g a => chainVal x ℓ e 0 ∈
    simProbes len allowed (chainVal x ℓ) g e 0 a Requests.empty)).trans ?_
  refine coord_zero_le secrets ε hε adv (fun x ℓ e' => chainVal x ℓ e' (len e')) e
    (fun x ℓ g a => simProbes len allowed (chainVal x ℓ) g e 0 a Requests.empty) (Q + 1) ?_ ?_ ?_
  · intro x ℓ w
    funext e'
    exact chainVal_update_x (hL e') fun h => by
      obtain ⟨rfl, h0⟩ := h
      omega
  · intro x ℓ g a w
    exact simProbes_congr len allowed g e 0 he
      (fun e' k hk hne => chainVal_update_x (hk.trans (hL e')) hne) a _
  · intro x ℓ g a ha
    exact simProbes_length len allowed _ g e 0 a _ Q (hQ _ a ha)

/-- The simulator for `(e, j + 1)` names the link `ℓ e j` with probability at most
    `(Q+1)/|X|`. -/
theorem coordS_le (hL : ∀ e, len e ≤ L) (adv : Adversary X X (Fin E → X) (Sel E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (e : Fin E) {j : ℕ} (hj : j + 1 < len e) :
    Pr{let w ← idealGame (L := L) len secrets adv}[Distinct len w.1 w.2.1 ∧
      chainVal w.1 w.2.1 e (j + 1) ∈ simProbes len allowed (chainVal w.1 w.2.1) w.2.2.1 e (j + 1)
        w.2.2.2 Requests.empty] ≤ ((Q + 1 : ℕ) : ℝ≥0∞) / Fintype.card X := by
  have hjL : j < L := by have := hL e; omega
  refine (ideal_le_tops len secrets adv (fun x ℓ g a => chainVal x ℓ e (j + 1) ∈
    simProbes len allowed (chainVal x ℓ) g e (j + 1) a Requests.empty)).trans ?_
  have h := coord_succ_le secrets adv (fun x ℓ e' => chainVal x ℓ e' (len e')) e ⟨j, hjL⟩
    (fun x ℓ g a => simProbes len allowed (chainVal x ℓ) g e (j + 1) a Requests.empty) (Q + 1)
    ?_ ?_ ?_
  · simpa only [chainVal_succ _ _ e hjL] using h
  · intro x ℓ w
    funext e'
    exact chainVal_update_ℓ (hL e') fun h => by
      obtain ⟨rfl, h0⟩ := h
      have h0' : len e' = j + 1 := h0
      omega
  · intro x ℓ g a w
    exact simProbes_congr len allowed g e (j + 1) (by omega)
      (fun e' k hk hne => chainVal_update_ℓ (hk.trans (hL e')) hne) a _
  · intro x ℓ g a ha
    exact simProbes_length len allowed _ g e (j + 1) a _ Q (hQ _ a ha)

end game

end prob

end Guess

variable {X : Type} {E t L : ℕ} (len : Fin E → ℕ)
variable [Fintype X] [DecidableEq X] [SampleableType X] (secrets : ProbComp (Fin E → X))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- In the ideal game with distinct chain values, the decisive opening is the
    undisclosed chain value of its own selection with probability at most
    `(Q+1)·(E·ε + E''/|X|)`, `E'' = ∑ e, (len e - 1)`. -/
theorem guessHit_le (hL : ∀ e, len e ≤ L) (ε : ℝ≥0∞)
    (hε : CommitReveal.GuessBound secrets ε)
    (adv : Adversary X X (Fin E → X) (Sel E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← idealGame (L := L) len secrets adv}[Distinct len w.1 w.2.1 ∧
      GuessHit len secrets allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) *
        ((E : ℝ≥0∞) * ε + ((∑ e, (len e - 1) : ℕ) : ℝ≥0∞) / Fintype.card X) := by
  classical
  have hcoord : ∀ e, ∀ d₀ ∈ Finset.range (len e),
      Pr{let w ← idealGame (L := L) len secrets adv}[Distinct len w.1 w.2.1 ∧
        chainVal w.1 w.2.1 e d₀ ∈ Guess.simProbes len allowed (chainVal w.1 w.2.1) w.2.2.1 e d₀
          w.2.2.2 Requests.empty] ≤
      if d₀ = 0 then ((Q + 1 : ℕ) : ℝ≥0∞) * ε else ((Q + 1 : ℕ) : ℝ≥0∞) / Fintype.card X := by
    intro e d₀ hd₀
    have hd₀' := Finset.mem_range.mp hd₀
    rcases d₀ with _ | j
    · simpa using Guess.coord0_le len secrets allowed hL ε hε adv Q hQ e hd₀'
    · simpa using Guess.coordS_le len secrets allowed hL adv Q hQ e hd₀'
  calc _ ≤ Pr{let w ← idealGame (L := L) len secrets adv}[∃ e, ∃ d₀ ∈ Finset.range (len e),
          Distinct len w.1 w.2.1 ∧ chainVal w.1 w.2.1 e d₀ ∈ Guess.simProbes len allowed
            (chainVal w.1 w.2.1) w.2.2.1 e d₀ w.2.2.2 Requests.empty] := by
        refine prEvent_mono _ _ _ fun w ⟨hD, hG⟩ => ?_
        obtain ⟨e, d₀, hd₀, h⟩ := Guess.cover len secrets allowed adm ht hD _ _ hG
        exact ⟨e, d₀, hd₀, hD, h⟩
    _ ≤ ∑ e, ∑ d₀ ∈ Finset.range (len e),
          Pr{let w ← idealGame (L := L) len secrets adv}[Distinct len w.1 w.2.1 ∧
            chainVal w.1 w.2.1 e d₀ ∈ Guess.simProbes len allowed (chainVal w.1 w.2.1) w.2.2.1 e d₀
              w.2.2.2 Requests.empty] :=
        (prEvent_exists_le _ _).trans
          (Finset.sum_le_sum fun e _ => prEvent_exists_finset_le _ _ _)
    _ ≤ ∑ e, ∑ d₀ ∈ Finset.range (len e), (if d₀ = 0 then ((Q + 1 : ℕ) : ℝ≥0∞) * ε else
          ((Q + 1 : ℕ) : ℝ≥0∞) / Fintype.card X) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d₀ hd₀ => hcoord e d₀ hd₀
    _ ≤ ∑ e, (((Q + 1 : ℕ) : ℝ≥0∞) * ε + ((len e - 1 : ℕ) : ℝ≥0∞) *
          (((Q + 1 : ℕ) : ℝ≥0∞) / Fintype.card X)) :=
        Finset.sum_le_sum fun e _ => Guess.sum_range_ite_le _ _ _
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum, div_eq_mul_inv]
        ring

end Introspection.Malleable.Chain
