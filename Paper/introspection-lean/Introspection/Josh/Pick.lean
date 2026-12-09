import Introspection.Josh.Union
import Introspection.Script.Main
import Introspection.Script.Signer

/-! A signer-drawn nonce does not stop a searcher that picks among the answers (answer 6 of the
    reply to issue 7: "a signer-drawn nonce does not fix the pair search while the searcher
    still chooses among the answers").

    **The signer of Theorem 2.** It draws `T` nonces uniformly and independently, runs one round
    per nonce, in order, and returns the first round whose search passes (`Construction.sign`).
    A forger who has seen that one answer needs another message whose challenge is satisfied by
    the openings in it. For one answer, a fresh uniform challenge does that with probability at
    most `α`: `ForgerBound`.

    **A searcher that picks.** Keep the nonces, drawn the same way by the signer, and the oracle.
    Let the searcher run every round and see all the answers that pass (`Construction.passing`),
    and let it choose which one the signer completes. It can look at the other message before it
    chooses, so it wins at the challenge `w` of the other message as soon as some passing answer
    is satisfied by it (`Construction.PickOpens`). Nothing about the nonces has changed; only the
    answer is no longer the first one. The chance of winning a try is that of `N` answers:

    * `ForgerBound.sign_le`: the first passing round, the answer of Theorem 2, is satisfied by a
      fresh uniform challenge with probability at most `α`.
    * `ForgerBound.pick_le`: a pick among the `N` passing answers is satisfied with probability
      at most `N * α` (the union bound, as in `ForgerBound.union`, over the passing rounds).
      `Construction.honest_imp_pick`: the answer of Theorem 2 is one of the choices.
      `Construction.exists_picker`: `PickOpens` is the win of the best picker.
      `ForgerBound.pick_le_rounds`: `N ≤ T`, so a signer that runs `T` rounds caps it at `T * α`.
      `Construction.pick_eq_sum_of_disjoint`, `Construction.pick_ge_of_disjoint`: if different
      passing answers are satisfied by disjoint sets of challenges, a pick gets the sum of the
      single-answer probabilities, at least `N * p` when each is at least `p`.
    * `ForgerBound.sign_label_le`, `ForgerBound.pick_label_le`: the same two statements in the
      experiment itself, the oracle table and the nonces drawn uniformly, and the other message
      `m' ≠ m` (with any nonce) read as a label of that table: at most `α`, and at most `q * α`
      when at most `q` rounds pass.
    * `ForgerBound.step3_pick`: Step 3 of the proof of Theorem 2 for a signer that may reply with
      any of `n` outcomes: its puzzle term `(Qc + 1) * α` becomes `n * ((Qc + 1) * α)`.
    * `challenges_collide`: with `T` uniform nonces and a uniform oracle, two rounds have the same
      challenge with probability at most `T (T - 1) / 2 * (1 / |R| + 1 / |W|)`.

    `PickToy` (next file) shows, in the toy of `UnionToy`, that these bounds are attained: a signer
    with uniform nonces and a uniform oracle gives a picker exactly `N * α`, and the first passing
    round exactly `α`. What stays outside: the other message is one label (many tries are
    `ForgerBound.union_tries`, a factor `Q`); the cost of the owner's side (`N / θ`) is not in
    this file (`PairCost` has the algebra); and nothing here bounds the whole game for a signer
    that picks, only the per-try term and the puzzle term of the last step of Theorem 2. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable MeasureTheory
open scoped ENNReal

variable {X V K P N S M R W G : Type} {t T : Nat}

section prob

/-- A continuation event that is a constant multiple of another one, for every value of a draw,
    stays a constant multiple after the draw. -/
theorem prEvent_bind_mul_const_all {m : Type → Type} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α : Type} (mx : m α)
    (f g : α → m Prop) (c : ℝ≥0∞) (h : ∀ a, prEvent (f a) = c * prEvent (g a)) :
    prEvent (mx >>= f) = c * prEvent (mx >>= g) := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  simp_rw [h]
  rw [lintegral_const_mul _ Measurable.of_discrete]

/-- `prEvent_bind_mul_const_all` for values in the support of the draw. -/
theorem prEvent_bind_mul_const {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (c : ℝ≥0∞) (h : ∀ a ∈ support mx, prEvent (f a) = c * prEvent (g a)) :
    prEvent (mx >>= f) = c * prEvent (mx >>= g) := by
  rw [bind_eq_attach_bind mx f, bind_eq_attach_bind mx g]
  exact prEvent_bind_mul_const_all _ _ _ _ fun a => h a.1 a.2

/-- **A table cell is a fresh uniform value.** Let `cond` and `S` ignore the cell `l` of a uniform
    table, and let `cond g` make `S g` a set of `q` values. Then the cell is in `S` and `cond`
    holds with probability `Pr[cond] * (q / |W|)`: given `cond`, the cell is one of `q` values
    out of `|W|`. -/
theorem prEvent_uniformTable_cell_mem {D : Type} [DecidableEq D] [Finite D] [Fintype W]
    [SampleableType W] [SampleableType (D → W)]
    (l : D) (cond : (D → W) → Prop) (S : (D → W) → Finset W) (q : ℕ)
    (hc : ∀ g u, cond (Function.update g l u) ↔ cond g)
    (hS : ∀ g u, S (Function.update g l u) = S g)
    (hq : ∀ g, cond g → (S g).card = q) :
    Pr{let g ← $ᵗ (D → W)}[cond g ∧ g l ∈ S g] =
      Pr{let g ← $ᵗ (D → W)}[cond g] * (q * (Fintype.card W : ℝ≥0∞)⁻¹) := by
  classical
  rw [prEvent_uniformTable_update (R := fun _ => W) l, pr_swap]
  simp only [hc, hS, Function.update_self]
  rw [mul_comm, show Pr{let g ← $ᵗ (D → W)}[cond g] =
    prEvent ($ᵗ (D → W) >>= fun g => pure (cond g)) from by
      rw [map_eq_bind_pure_comp]; rfl]
  refine prEvent_bind_mul_const _ _ _ _ fun g _ => ?_
  by_cases hcg : cond g
  · simp only [hcg, true_and]
    have hf : (Finset.univ.filter fun a => a ∈ S g) = S g := by
      ext a
      simp
    rw [SampleableType.prEvent_uniformSample, hf, hq g hcg, div_eq_mul_inv]
    simp
  · simp [hcg]

end prob

namespace Construction

/-- The openings in the released payload `g₀` are enough for a message whose challenge is `w`:
    some payload `g` passes the puzzle checks at `w`, has a valid base signature, and that base
    signature is a variant of the released one (it uses only what `g₀` opened). This is the event
    that `ForgerBound` bounds. -/
def Opens (c : Construction X V K P N S t W G) (H : X → V) (k : K) (g₀ : G) (w : W) : Prop :=
  ∃ g, c.check (c.base.pk k) w g = true ∧
    c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
    c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full g₀)

/-- `PicksWin` of `ForgerBound.union_picksWin` says that some candidate payload is opened. -/
theorem picksWin_iff (c : Construction X V K P N S t W G) (H : X → V) (k : K) {n : ℕ}
    (gs : Fin n → G) (w : W) : c.PicksWin H k gs w ↔ ∃ i, c.Opens H k (gs i) w :=
  Iff.rfl

/-- The passing rounds of a run. The signer has the oracle table `chal`, the message `m` and the
    nonces `ρs`; round `j` passes when its search returns a payload at the challenge
    `chal (m, ρs j)`. These are the answers that a searcher can choose among. -/
def passing (c : Construction X V K P N S t W G) (H : X → V) (k : K) (chal : M × R → W) (m : M)
    (ρs : Fin T → R) : Finset (Fin T) :=
  Finset.univ.filter fun j => (c.search H k (chal (m, ρs j))).isSome = true

/-- A searcher that sees the passing answers of the run and the challenge `w` of the other
    message can hand back an answer that the other message satisfies exactly when this holds:
    some passing round has a payload `g` whose openings are enough for `w` (`Opens`). Its
    probability is the best that a picking searcher can do against one other message. -/
def PickOpens (c : Construction X V K P N S t W G) (H : X → V) (k : K) (chal : M × R → W)
    (m : M) (ρs : Fin T → R) (w : W) : Prop :=
  ∃ j g, c.search H k (chal (m, ρs j)) = some g ∧ c.Opens H k g w

/-- **The best picker.** A picker is a function from the challenge `w` of the other message to the
    round whose answer it hands back. Some picker wins at every `w` at which any picker could:
    when `PickOpens` holds it names a passing round whose answer the other message satisfies. So
    the probability of `PickOpens` is that of the best picker. -/
theorem exists_picker (c : Construction X V K P N S t W G) (H : X → V) (k : K)
    (chal : M × R → W) (m : M) (ρs : Fin T → R) :
    ∃ pick : W → Option (Fin T), ∀ w, c.PickOpens H k chal m ρs w ↔
      ∃ j g, pick w = some j ∧ c.search H k (chal (m, ρs j)) = some g ∧ c.Opens H k g w := by
  classical
  refine ⟨fun w => if h : c.PickOpens H k chal m ρs w then some h.choose else none, fun w => ?_⟩
  constructor
  · intro h
    obtain ⟨g, hg, ho⟩ := h.choose_spec
    exact ⟨h.choose, g, by simp [h], hg, ho⟩
  · rintro ⟨j, g, -, hg, ho⟩
    exact ⟨j, g, hg, ho⟩

/-- The answer of the signer of Theorem 2, the first passing round, is one of the choices: what
    it gets, a picking searcher gets. -/
theorem honest_imp_pick (c : Construction X V K P N S t W G) (H : X → V) (k : K)
    (chal : M × R → W) (m : M) (ρs : Fin T → R) {ρ : R} {g : G}
    (h : c.sign H chal k m ρs = some (ρ, g)) {w : W} (hw : c.Opens H k g w) :
    c.PickOpens H k chal m ρs w := by
  obtain ⟨j, -, hg, -⟩ := (c.sign_eq_some_iff H chal k m ρs ρ g).mp h
  exact ⟨j, g, hg, hw⟩

/-- A signer that answers has at least one passing round. -/
theorem passing_card_pos (c : Construction X V K P N S t W G) (H : X → V) (k : K)
    (chal : M × R → W) (m : M) (ρs : Fin T → R) {ρ : R} {g : G}
    (h : c.sign H chal k m ρs = some (ρ, g)) : 0 < (c.passing H k chal m ρs).card := by
  obtain ⟨j, -, hg, -⟩ := (c.sign_eq_some_iff H chal k m ρs ρ g).mp h
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hg]⟩⟩

/-- The answer and the passing rounds depend on the table only at the labels `(m, ρs j)` of the
    rounds. -/
theorem sign_congr (c : Construction X V K P N S t W G) (H : X → V) (k : K) (m : M)
    (ρs : Fin T → R) {chal chal' : M × R → W} (h : ∀ j, chal' (m, ρs j) = chal (m, ρs j)) :
    c.sign H chal' k m ρs = c.sign H chal k m ρs := by
  unfold sign
  simp only [h]

theorem passing_congr (c : Construction X V K P N S t W G) (H : X → V) (k : K) (m : M)
    (ρs : Fin T → R) {chal chal' : M × R → W} (h : ∀ j, chal' (m, ρs j) = chal (m, ρs j)) :
    c.passing H k chal' m ρs = c.passing H k chal m ρs := by
  unfold passing
  simp only [h]

theorem pickOpens_congr (c : Construction X V K P N S t W G) (H : X → V) (k : K) (m : M)
    (ρs : Fin T → R) {chal chal' : M × R → W} (h : ∀ j, chal' (m, ρs j) = chal (m, ρs j))
    (w : W) : c.PickOpens H k chal' m ρs w ↔ c.PickOpens H k chal m ρs w := by
  unfold PickOpens
  simp only [h]

/-- **The first passing round.** The answer of the signer of Theorem 2 is a payload that the
    search returned, so a fresh uniform challenge is satisfied by its openings with probability
    at most `α`, whatever the nonces and the oracle were. -/
theorem ForgerBound.sign_le [SampleableType W] {c : Construction X V K P N S t W G} {α : ℝ≥0∞}
    (hα : c.ForgerBound α) (H : X → V) (k : K) (chal : M × R → W) (m : M) (ρs : Fin T → R)
    {ρ : R} {g : G} (h : c.sign H chal k m ρs = some (ρ, g)) :
    Pr{let w ← $ᵗ W}[c.Opens H k g w] ≤ α := by
  obtain ⟨j, -, hg, -⟩ := (c.sign_eq_some_iff H chal k m ρs ρ g).mp h
  exact hα H k g ⟨_, hg⟩

/-- **A pick among the passing answers.** Whatever the nonces and the oracle were, a fresh
    uniform challenge is satisfied by the openings of some passing answer with probability at
    most `N * α`, `N` the number of passing rounds. The nonces and the oracle are fixed in this
    statement, so it holds for nonces drawn uniformly by the signer, and for any others. -/
theorem ForgerBound.pick_le [SampleableType W] {c : Construction X V K P N S t W G} {α : ℝ≥0∞}
    (hα : c.ForgerBound α) (H : X → V) (k : K) (chal : M × R → W) (m : M) (ρs : Fin T → R) :
    Pr{let w ← $ᵗ W}[c.PickOpens H k chal m ρs w] ≤ (c.passing H k chal m ρs).card * α := by
  have hj : ∀ j ∈ c.passing H k chal m ρs,
      Pr{let w ← $ᵗ W}[∃ g, c.search H k (chal (m, ρs j)) = some g ∧ c.Opens H k g w] ≤ α := by
    intro j hj
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
    refine le_trans (prEvent_mono _ _ _ fun w hw => ?_) (hα H k g ⟨_, hg⟩)
    obtain ⟨g', hg', ho⟩ := hw
    obtain rfl := Option.some.inj (hg.symm.trans hg')
    exact ho
  refine le_trans (prEvent_mono _ _ (fun w => ∃ j ∈ c.passing H k chal m ρs, ∃ g,
    c.search H k (chal (m, ρs j)) = some g ∧ c.Opens H k g w) fun w hw => ?_)
    (prEvent_exists_finset_le_card_mul _ ($ᵗ W) _ hj)
  obtain ⟨j, g, hg, ho⟩ := hw
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hg]⟩, g, hg, ho⟩

/-- **Disjoint answers add up.** If no challenge is satisfied by the openings of two different
    passing answers, a pick among them is satisfied with probability exactly the sum of the
    single-answer probabilities. This is what a lower bound for a real lock needs besides a lower
    bound on the single-answer probability (`ForgerBound` gives only upper bounds); `PickToy` is
    the case in which both hold. -/
theorem pick_eq_sum_of_disjoint [SampleableType W] (c : Construction X V K P N S t W G) (H : X → V)
    (k : K) (chal : M × R → W) (m : M) (ρs : Fin T → R)
    (hdisj : ∀ w, ∀ i ∈ c.passing H k chal m ρs, ∀ j ∈ c.passing H k chal m ρs,
      (∃ g, c.search H k (chal (m, ρs i)) = some g ∧ c.Opens H k g w) →
      (∃ g, c.search H k (chal (m, ρs j)) = some g ∧ c.Opens H k g w) → i = j) :
    Pr{let w ← $ᵗ W}[c.PickOpens H k chal m ρs w] =
      ∑ j ∈ c.passing H k chal m ρs,
        Pr{let w ← $ᵗ W}[∃ g, c.search H k (chal (m, ρs j)) = some g ∧ c.Opens H k g w] := by
  rw [← prEvent_exists_finset_eq_sum (c.passing H k chal m ρs) ($ᵗ W) _ hdisj]
  refine prEvent_congr _ _ _ fun w => ⟨?_, ?_⟩
  · rintro ⟨j, g, hg, ho⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hg]⟩, g, hg, ho⟩
  · rintro ⟨j, -, g, hg, ho⟩
    exact ⟨j, g, hg, ho⟩

/-- **A lower bound from disjoint answers.** If different passing answers are satisfied by
    disjoint sets of challenges, and each is satisfied with probability at least `p`, a pick among
    the `N` passing answers is satisfied with probability at least `N * p`. -/
theorem pick_ge_of_disjoint [SampleableType W] (c : Construction X V K P N S t W G) (H : X → V)
    (k : K) (chal : M × R → W) (m : M) (ρs : Fin T → R) {p : ℝ≥0∞}
    (hdisj : ∀ w, ∀ i ∈ c.passing H k chal m ρs, ∀ j ∈ c.passing H k chal m ρs,
      (∃ g, c.search H k (chal (m, ρs i)) = some g ∧ c.Opens H k g w) →
      (∃ g, c.search H k (chal (m, ρs j)) = some g ∧ c.Opens H k g w) → i = j)
    (hp : ∀ j ∈ c.passing H k chal m ρs,
      p ≤ Pr{let w ← $ᵗ W}[∃ g, c.search H k (chal (m, ρs j)) = some g ∧ c.Opens H k g w]) :
    (c.passing H k chal m ρs).card * p ≤ Pr{let w ← $ᵗ W}[c.PickOpens H k chal m ρs w] := by
  rw [c.pick_eq_sum_of_disjoint H k chal m ρs hdisj]
  simpa using Finset.card_nsmul_le_sum _ _ p hp

/-- **A signer that runs `T` rounds caps the picker at `T * α`.** The number of passing answers is
    at most the number of rounds, so a signer that draws only `T` nonces, uniform or not, limits
    every pick to `T * α`: the room of nonces is the cap on `N`. -/
theorem ForgerBound.pick_le_rounds [SampleableType W] {c : Construction X V K P N S t W G}
    {α : ℝ≥0∞} (hα : c.ForgerBound α) (H : X → V) (k : K) (chal : M × R → W) (m : M)
    (ρs : Fin T → R) : Pr{let w ← $ᵗ W}[c.PickOpens H k chal m ρs w] ≤ T * α := by
  have hcard : (c.passing H k chal m ρs).card ≤ T :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
  exact (hα.pick_le H k chal m ρs).trans (by gcongr)

/-- Step 3 of the proof of Theorem 2 for a signer that may reply with any of `n` outcomes
    `r 0, ..., r (n - 1)` of its rounds (the nonce, the payload and the challenge of a passing
    round, each payload found by the search at its challenge). The outcomes are fixed before the
    table is sampled, as in the ideal game; the table is then uniform, and the event is that, for
    some outcome, the adversary's run is won on a new message by a variant of the payload of that
    outcome. A signer that picks the outcome with hindsight wins exactly then. The puzzle term of
    Theorem 2, `(Qc + 1) * α`, is multiplied by `n`. -/
theorem ForgerBound.step3_pick [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    [SampleableType W] {c : Construction X V K P N S t W G} {α : ℝ≥0∞} (hα : c.ForgerBound α)
    (H : X → V) (k : K) (a : Tree X V M R W G) (Qc : Nat) (ha : a.Within Qc) {n : ℕ}
    (r : Fin n → Option (R × G × W))
    (hr : ∀ i ρ g w, r i = some (ρ, g, w) → c.search H k w = some g) :
    Pr{let chal ← $ᵗ (M × R → W)}[∃ i, c.varWin H chal k a (r i)] ≤ n * ((Qc + 1) * α) := by
  have h := prEvent_exists_le_card_mul ($ᵗ (M × R → W))
    (fun (i : Fin n) (chal : M × R → W) => c.varWin H chal k a (r i))
    (fun i => c.step3 α hα H k a Qc ha (r i) (hr i))
  simpa only [Fintype.card_fin] using h

section table

variable [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType W]
  [SampleableType R]

/-- **The first passing round, in the experiment.** The oracle table and the nonces are drawn
    uniformly, as in `Construction.experiment`, and `m' ≠ m` is another message with any nonce
    `ρ'`: its challenge `chal (m', ρ')` is a cell of the table that no round of the signer reads.
    The probability that the answer of the signer is satisfied by that other message is at most
    `α`. -/
theorem ForgerBound.sign_label_le {c : Construction X V K P N S t W G} {α : ℝ≥0∞}
    (hα : c.ForgerBound α) (H : X → V) (k : K) (m m' : M) (hm : m' ≠ m) (ρ' : R) (T : ℕ) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R)}[
      ∃ ρ g, c.sign H chal k m ρs = some (ρ, g) ∧ c.Opens H k g (chal (m', ρ'))] ≤ α := by
  refine le_of_eq_of_le (pr_swap _ _ _) ?_
  refine prEvent_bind_le' _ _ _ fun ρs _ => ?_
  refine prEvent_uniformTable_cell_le (m', ρ') _ _ fun g => ?_
  have hupd (u : W) (j : Fin T) : Function.update g (m', ρ') u (m, ρs j) = g (m, ρs j) :=
    Function.update_of_ne (fun e => hm (congrArg Prod.fst e).symm) _ _
  rcases hs : c.sign H g k m ρs with _ | ⟨ρ, g₀⟩
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun u hu => ?_) zero_le
    obtain ⟨ρ₁, g₁, h1, -⟩ := hu
    rw [c.sign_congr H k m ρs (hupd u), hs] at h1
    exact absurd h1 (by simp)
  · refine le_trans (prEvent_mono _ _ _ fun u hu => ?_) (hα.sign_le H k g m ρs hs)
    obtain ⟨ρ₁, g₁, h1, ho⟩ := hu
    rw [c.sign_congr H k m ρs (hupd u), hs] at h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    rwa [Function.update_self] at ho

/-- **A pick among at most `q` passing answers, in the experiment.** The same experiment: the
    oracle table and the nonces uniform, `m' ≠ m` another message with any nonce `ρ'`. The
    probability that at most `q` rounds pass and some passing answer is satisfied by the other
    message is at most `q * α`. -/
theorem ForgerBound.pick_label_le {c : Construction X V K P N S t W G} {α : ℝ≥0∞}
    (hα : c.ForgerBound α) (H : X → V) (k : K) (m m' : M) (hm : m' ≠ m) (ρ' : R) (T q : ℕ) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R)}[
      (c.passing H k chal m ρs).card ≤ q ∧
        c.PickOpens H k chal m ρs (chal (m', ρ'))] ≤ q * α := by
  refine le_of_eq_of_le (pr_swap _ _ _) ?_
  refine prEvent_bind_le' _ _ _ fun ρs _ => ?_
  refine prEvent_uniformTable_cell_le (m', ρ') _ _ fun g => ?_
  have hupd (u : W) (j : Fin T) : Function.update g (m', ρ') u (m, ρs j) = g (m, ρs j) :=
    Function.update_of_ne (fun e => hm (congrArg Prod.fst e).symm) _ _
  by_cases hq : (c.passing H k g m ρs).card ≤ q
  · refine le_trans (prEvent_mono _ _ _ fun u hu => ?_)
      ((hα.pick_le H k g m ρs).trans (by gcongr))
    rw [Function.update_self] at hu
    exact (c.pickOpens_congr H k m ρs (hupd u) u).mp hu.2
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun u hu => hq ?_) zero_le
    rw [← c.passing_congr H k m ρs (hupd u)]
    exact hu.1

end table

end Construction

section collide

variable [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [Fintype W] [SampleableType W]
  [SampleableType R]

/-- Two given rounds have the same challenge with probability at most `1 / |R| + 1 / |W|`: their
    nonces are equal, or the oracle takes the same value at two different labels. -/
theorem challenges_collide_pair (m : M) (a b : Fin T) (hab : a ≠ b) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R)}[chal (m, ρs a) = chal (m, ρs b)] ≤
      (Fintype.card R : ℝ≥0∞)⁻¹ + (Fintype.card W : ℝ≥0∞)⁻¹ := by
  have h := prEvent_le_prEvent_add_prEvent_of_imp
    (do let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R); pure (chal, ρs) : ProbComp _)
    (p := fun x => x.1 (m, x.2 a) = x.1 (m, x.2 b))
    (q := fun x => x.2 a ≠ x.2 b ∧ x.1 (m, x.2 a) = x.1 (m, x.2 b))
    (r := fun x => x.2 a = x.2 b) (fun x hp hr => ⟨hr, hp⟩)
  simp only [prEvent_norm] at h
  refine h.trans ((add_le_add ?_ ?_).trans_eq (add_comm _ _))
  · -- different nonces: the oracle takes the same value at two labels
    refine le_of_eq_of_le (pr_swap _ _ _) ?_
    refine prEvent_bind_le' _ _ _ fun ρs _ => ?_
    by_cases hρ : ρs a = ρs b
    · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun chal h => h.1 hρ) zero_le
    · refine prEvent_uniformTable_cell_le (m, ρs a) _ _ fun g => ?_
      have hne : (m, ρs b) ≠ (m, ρs a) := fun e => hρ (congrArg Prod.snd e).symm
      refine le_trans (prEvent_mono _ _ (fun u => u = g (m, ρs b)) fun u hu => ?_)
        (SampleableType.prEvent_uniformSample_eq_singleton (g (m, ρs b))).le
      rw [Function.update_self, Function.update_of_ne hne] at hu
      exact hu.2
  · -- equal nonces
    refine prEvent_bind_le' _ _ _ fun chal _ => ?_
    have h1 := nonce_hit (R := R) b (fun ρs => [ρs a])
      (fun ρs u => by simp [Function.update_of_ne hab]) 1 fun _ => by simp
    refine le_trans (prEvent_mono _ _ (fun ρs => ρs b ∈ [ρs a])
      fun ρs h => List.mem_singleton.mpr h.symm) (h1.trans_eq ?_)
    simp

/-- **Two rounds with the same challenge.** With the oracle table and `T` nonces drawn
    uniformly, two different rounds of the signer have the same challenge with probability at
    most `T (T - 1) / 2 * (1 / |R| + 1 / |W|)`. -/
theorem challenges_collide (m : M) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R)}[
      ∃ i j, i ≠ j ∧ chal (m, ρs i) = chal (m, ρs j)] ≤
      ((T * (T - 1) / 2 : ℕ) : ℝ≥0∞) *
        ((Fintype.card R : ℝ≥0∞)⁻¹ + (Fintype.card W : ℝ≥0∞)⁻¹) := by
  classical
  let pairs := (Finset.univ : Finset (Fin T)).powersetCard 2
  have hcard : pairs.card = T * (T - 1) / 2 := by
    simp [pairs, Finset.card_powersetCard, Nat.choose_two_right]
  let mx : ProbComp ((M × R → W) × (Fin T → R)) := do
    let chal ← $ᵗ (M × R → W)
    let ρs ← $ᵗ (Fin T → R)
    pure (chal, ρs)
  have hpair : ∀ s ∈ pairs, Pr{let x ← mx}[
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ x.1 (m, x.2 i) = x.1 (m, x.2 j)] ≤
      (Fintype.card R : ℝ≥0∞)⁻¹ + (Fintype.card W : ℝ≥0∞)⁻¹ := by
    intro s hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    simp only [mx, prEvent_norm]
    refine le_trans ?_ (challenges_collide_pair m a b hab)
    refine prEvent_bind_mono' _ _ _ fun chal _ => prEvent_mono _ _ _ fun ρs hρ => ?_
    obtain ⟨i, hi, j, hj, hij, he⟩ := hρ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · exact he
    · exact he.symm
    · exact absurd rfl hij
  have h := prEvent_exists_finset_le_card_mul pairs mx
    (fun s x => ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ x.1 (m, x.2 i) = x.1 (m, x.2 j)) hpair
  simp only [mx, prEvent_norm] at h
  rw [← hcard]
  refine le_trans ?_ h
  refine prEvent_bind_mono' _ _ _ fun chal _ => prEvent_mono _ _ _ fun ρs hρ => ?_
  obtain ⟨i, j, hij, he⟩ := hρ
  exact ⟨{i, j}, by simp [pairs, Finset.card_pair hij], i, by simp, j, by simp, hij, he⟩

end collide

end Introspection.Script
