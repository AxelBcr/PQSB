import Introspection.Malleable.Chain.GuessSim

/-! Proposition 1 for hash chains, step 2: the real run and the simulator stay in lockstep
    until the point of the chain value is named (`lockstep`, `cover`). Used by `Guess.lean`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Guess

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

end Guess
end Introspection.Malleable.Chain
