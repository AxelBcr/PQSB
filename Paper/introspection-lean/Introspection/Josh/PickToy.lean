import Introspection.Josh.Pick
import Introspection.Josh.UnionToy

/-! A signer-drawn nonce does not stop a picker: the factor `N` is attained (answer 6 of the reply
    to issue 7; the statements of `Pick.lean`, in a toy).

    The toy of `UnionToy`: `m` challenges and `n ≤ m` payloads. A round passes exactly when its
    challenge is below `n`, and then its payload is its challenge; the openings of a payload are
    enough for a message exactly when that message has the same challenge. So a fresh uniform
    challenge satisfies one given answer with probability `1 / m`, the forger's bound of the toy
    is `α = 1 / m` (`UnionToy.forgerBound`), and different answers are satisfied by different
    challenges. The signer of the toy is that of Theorem 2: it draws its nonces uniformly, and
    round `j` reads the oracle table at the label `(m₀, ρs j)`.

    One run (any oracle table, any nonces), and a fresh uniform challenge `w` for the other
    message:
    * `opens_eq`: the answer of the first passing round is satisfied with probability exactly
      `α`; `ForgerBound.sign_le` is an equality.
    * `pick_eq`: a pick among the passing answers is satisfied with probability exactly the
      number of different challenges among the passing rounds, over `m`
      (`disjoint_of_distinct`: the answers are then satisfied by disjoint sets of challenges, the
      case of `Construction.pick_eq_sum_of_disjoint`).
    * `sign_vs_pick`: when no two passing rounds have the same challenge (`DistinctAnswers`),
      that is `N * α` for `N` passing rounds: `N` times the single-answer chance, the bound of
      `ForgerBound.pick_le`, attained. `sign_lt_pick`: strictly more as soon as `N ≥ 2`.

    The nonces and the oracle drawn uniformly, as in the experiment of Theorem 2:
    * `distinct_answers_typical`: a run has `DistinctAnswers` except with probability at most
      `T (T - 1) / 2 * (1 / |R| + 1 / m)` (`challenges_collide`): the nonce term of Theorem 2
      and a birthday term of the oracle.
    * `pick_typical`: so, except with that probability, a run of the signer with uniform nonces
      is one in which a picking searcher wins a try with probability exactly `N * α`.

    The other message as a label of the same table (`m' ≠ m₀`, any nonce `ρ'`), the experiment
    of `ForgerBound.sign_label_le` and `ForgerBound.pick_label_le`:
    * `sign_label_eq`: the probability that the signer answers and the other message is satisfied
      by its answer is exactly `α` times the probability that the signer answers.
    * `pick_label_eq`: the probability that the run has exactly `q` passing rounds with different
      challenges and the other message is satisfied by a pick is exactly `q * α` times the
      probability of such a run.

    This is a toy. It shows that nothing in `ForgerBound` and in the uniformity of the nonces
    gives a better bound than `N * α` for a searcher that picks among `N` passing answers; it
    does not show that the pair search of the real lock reaches `N * α`, which needs that the
    sets of challenges that admit a variant of different answers are nearly disjoint. -/
namespace Introspection.Josh.PickToy
open OracleComp OracleSpec Malleable Introspection.Script Introspection.Josh.UnionToy
open scoped ENNReal

variable {M R : Type} {T : ℕ}

/-- A round of the toy passes with the payload `g` exactly when its challenge is the value of `g`. -/
theorem search_eq_some_iff (n m : ℕ) (H : Unit → Unit) (k : Unit) (w : Fin m) (g : Fin n) :
    (toy n m).search H k w = some g ↔ w.val = g.val := by
  by_cases hw : w.val < n
  · simp [toy, hw, Fin.ext_iff]
  · have h : ¬ w.val = g.val := by
      have := g.2
      omega
    simp [toy, hw, h]

/-- In the toy, the openings of the payload `g` are enough for the message whose challenge is `w`
    exactly when `w` is the challenge of `g`. -/
theorem opens_iff (n m : ℕ) (H : Unit → Unit) (k : Unit) (g : Fin n) (w : Fin m) :
    (toy n m).Opens H k g w ↔ w.val = g.val := by
  constructor
  · rintro ⟨g', hc, -, hm⟩
    exact ((passes_iff n m H k g g' w).mp ⟨hc, hm⟩).1
  · intro hw
    exact ⟨g, decide_eq_true hw, rfl, ((passes_iff n m H k g g w).mpr ⟨hw, rfl⟩).2⟩

/-- **The first passing round keeps the single-answer term.** The answer of the signer of the toy,
    whatever the nonces and the oracle, is satisfied by a fresh uniform challenge with
    probability exactly `α = 1 / m`. -/
theorem opens_eq (n m : ℕ) [NeZero m] (hnm : n ≤ m) (H : Unit → Unit) (k : Unit) (g : Fin n) :
    Pr{let w ← $ᵗ (Fin m)}[(toy n m).Opens H k g w] = (m : ℝ≥0∞)⁻¹ := by
  have h := SampleableType.prEvent_uniformSample_eq_singleton
    (⟨g.val, lt_of_lt_of_le g.2 hnm⟩ : Fin m)
  rw [Fintype.card_fin] at h
  rw [← h]
  exact prEvent_congr _ _ _ fun w => by simp [opens_iff, Fin.ext_iff]

/-- The challenges of the passing rounds of a run of the toy. -/
def answerSet (n m : ℕ) (H : Unit → Unit) (k : Unit) (chal : M × R → Fin m) (m₀ : M)
    (ρs : Fin T → R) : Finset (Fin m) :=
  ((toy n m).passing H k chal m₀ ρs).image fun j => chal (m₀, ρs j)

/-- A picking searcher wins at `w` exactly when `w` is the challenge of a passing round. -/
theorem pickOpens_iff (n m : ℕ) (H : Unit → Unit) (k : Unit) (chal : M × R → Fin m) (m₀ : M)
    (ρs : Fin T → R) (w : Fin m) :
    (toy n m).PickOpens H k chal m₀ ρs w ↔ w ∈ answerSet n m H k chal m₀ ρs := by
  constructor
  · rintro ⟨j, g, hg, ho⟩
    have h1 := (search_eq_some_iff n m H k _ g).mp hg
    have h2 := (opens_iff n m H k g w).mp ho
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hg]⟩,
      Fin.ext (by omega)⟩
  · intro hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
    exact ⟨j, g, hg, (opens_iff n m H k g _).mpr ((search_eq_some_iff n m H k _ g).mp hg)⟩

/-- **A pick among the passing answers.** For a run of the signer of the toy, a fresh uniform
    challenge is satisfied by some passing answer with probability exactly the number of
    different challenges among the passing rounds, over `m`. -/
theorem pick_eq (n m : ℕ) [NeZero m] (H : Unit → Unit) (k : Unit) (chal : M × R → Fin m)
    (m₀ : M) (ρs : Fin T → R) :
    Pr{let w ← $ᵗ (Fin m)}[(toy n m).PickOpens H k chal m₀ ρs w] =
      (answerSet n m H k chal m₀ ρs).card * (m : ℝ≥0∞)⁻¹ := by
  classical
  have hf : (Finset.univ.filter fun w : Fin m => w ∈ answerSet n m H k chal m₀ ρs) =
      answerSet n m H k chal m₀ ρs := by
    ext w
    simp
  rw [prEvent_congr _ _ _ (pickOpens_iff n m H k chal m₀ ρs),
    SampleableType.prEvent_uniformSample, hf, Fintype.card_fin, div_eq_mul_inv]

/-- No two passing rounds of the run have the same challenge: the passing answers are different
    payloads. -/
def DistinctAnswers (n m : ℕ) (H : Unit → Unit) (k : Unit) (chal : M × R → Fin m) (m₀ : M)
    (ρs : Fin T → R) : Prop :=
  Set.InjOn (fun j => chal (m₀, ρs j)) ((toy n m).passing H k chal m₀ ρs : Set (Fin T))

/-- With different passing answers, the number of challenges that a pick can answer is the number
    of passing rounds. -/
theorem pick_eq_of_distinct (n m : ℕ) [NeZero m] (H : Unit → Unit) (k : Unit)
    (chal : M × R → Fin m) (m₀ : M) (ρs : Fin T → R) (hd : DistinctAnswers n m H k chal m₀ ρs) :
    Pr{let w ← $ᵗ (Fin m)}[(toy n m).PickOpens H k chal m₀ ρs w] =
      ((toy n m).passing H k chal m₀ ρs).card * (m : ℝ≥0∞)⁻¹ := by
  rw [pick_eq, answerSet, Finset.card_image_of_injOn hd]

/-- In the toy, different passing answers are satisfied by different challenges: the hypothesis of
    `Construction.pick_eq_sum_of_disjoint` holds when no two passing rounds have the same
    challenge. -/
theorem disjoint_of_distinct (n m : ℕ) (H : Unit → Unit) (k : Unit) (chal : M × R → Fin m)
    (m₀ : M) (ρs : Fin T → R) (hd : DistinctAnswers n m H k chal m₀ ρs) (w : Fin m) :
    ∀ i ∈ (toy n m).passing H k chal m₀ ρs, ∀ j ∈ (toy n m).passing H k chal m₀ ρs,
      (∃ g, (toy n m).search H k (chal (m₀, ρs i)) = some g ∧ (toy n m).Opens H k g w) →
      (∃ g, (toy n m).search H k (chal (m₀, ρs j)) = some g ∧ (toy n m).Opens H k g w) →
        i = j := by
  rintro i hi j hj ⟨g, hg, ho⟩ ⟨g', hg', ho'⟩
  have h1 := (search_eq_some_iff n m H k _ g).mp hg
  have h2 := (opens_iff n m H k g w).mp ho
  have h3 := (search_eq_some_iff n m H k _ g').mp hg'
  have h4 := (opens_iff n m H k g' w).mp ho'
  refine hd hi hj (Fin.ext ?_)
  show (chal (m₀, ρs i)).val = (chal (m₀, ρs j)).val
  omega

/-- **Side by side, one run of the signer of the toy.** The signer draws its nonces (any nonces,
    so uniform ones too), the oracle is any table, and no two passing rounds have the same
    challenge. The answer of the first passing round is satisfied by a fresh uniform challenge
    with probability exactly `α = 1 / m`, the forger's bound of the toy. A searcher that picks
    among the `N` passing answers wins with probability exactly `N * α`: the bound of
    `ForgerBound.pick_le`, attained, `N` times larger. -/
theorem sign_vs_pick (n m : ℕ) [NeZero m] (hnm : n ≤ m) (H : Unit → Unit) (k : Unit)
    (chal : M × R → Fin m) (m₀ : M) (ρs : Fin T → R) {ρ : R} {g : Fin n}
    (hs : (toy n m).sign H chal k m₀ ρs = some (ρ, g))
    (hd : DistinctAnswers n m H k chal m₀ ρs) :
    Pr{let w ← $ᵗ (Fin m)}[(toy n m).Opens H k g w] = (m : ℝ≥0∞)⁻¹ ∧
      Pr{let w ← $ᵗ (Fin m)}[(toy n m).PickOpens H k chal m₀ ρs w] =
        ((toy n m).passing H k chal m₀ ρs).card * (m : ℝ≥0∞)⁻¹ ∧
      0 < ((toy n m).passing H k chal m₀ ρs).card :=
  ⟨opens_eq n m hnm H k g, pick_eq_of_distinct n m H k chal m₀ ρs hd,
    (toy n m).passing_card_pos H k chal m₀ ρs hs⟩

/-- With at least two different passing answers, a picking searcher wins strictly more often than
    the answer `g` of the first passing round (`_hs`: `g` is that answer; the proof does not need
    it, as `opens_eq` holds for every payload). -/
theorem sign_lt_pick (n m : ℕ) [NeZero m] (hnm : n ≤ m) (H : Unit → Unit) (k : Unit)
    (chal : M × R → Fin m) (m₀ : M) (ρs : Fin T → R) {ρ : R} {g : Fin n}
    (_hs : (toy n m).sign H chal k m₀ ρs = some (ρ, g))
    (hd : DistinctAnswers n m H k chal m₀ ρs)
    (h2 : 2 ≤ ((toy n m).passing H k chal m₀ ρs).card) :
    Pr{let w ← $ᵗ (Fin m)}[(toy n m).Opens H k g w] <
      Pr{let w ← $ᵗ (Fin m)}[(toy n m).PickOpens H k chal m₀ ρs w] := by
  rw [opens_eq n m hnm H k g, pick_eq_of_distinct n m H k chal m₀ ρs hd]
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h0 : (m : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m)
  have ht : (m : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hm0
  calc (m : ℝ≥0∞)⁻¹ = 1 * (m : ℝ≥0∞)⁻¹ := (one_mul _).symm
    _ < _ := by
      refine (ENNReal.mul_lt_mul_iff_left h0 ht).mpr ?_
      exact_mod_cast lt_of_lt_of_le one_lt_two h2

section typical

variable [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType R]

/-- **Different answers are typical.** With the oracle table and the `T` nonces of the signer drawn
    uniformly, a run has two passing rounds with the same challenge with probability at most
    `T (T - 1) / 2 * (1 / |R| + 1 / m)`. -/
theorem distinct_answers_typical (n m : ℕ) [NeZero m] (H : Unit → Unit) (k : Unit) (m₀ : M)
    (T : ℕ) :
    Pr{let chal ← $ᵗ (M × R → Fin m); let ρs ← $ᵗ (Fin T → R)}[
      ¬ DistinctAnswers n m H k chal m₀ ρs] ≤
      ((T * (T - 1) / 2 : ℕ) : ℝ≥0∞) *
        ((Fintype.card R : ℝ≥0∞)⁻¹ + (m : ℝ≥0∞)⁻¹) := by
  have h := challenges_collide (M := M) (R := R) (W := Fin m) (T := T) m₀
  rw [Fintype.card_fin] at h
  refine le_trans ?_ h
  refine prEvent_bind_mono' _ _ _ fun chal _ => prEvent_mono _ _ _ fun ρs hρ => ?_
  simp only [DistinctAnswers, Set.InjOn, not_forall] at hρ
  obtain ⟨i, hi, j, hj, he, hne⟩ := hρ
  exact ⟨i, j, fun e => hne (by rw [e]), he⟩

/-- **A picker wins `N` times as often, with signer-drawn nonces.** The signer of the toy draws
    its nonces uniformly and the oracle is uniform. Except with probability at most
    `T (T - 1) / 2 * (1 / |R| + 1 / m)`, a searcher that picks among the passing answers wins a
    try against a fresh uniform challenge with probability exactly `N * (1 / m)`, `N` the number
    of passing rounds; the answer of the first passing round gets `1 / m` (`opens_eq`). -/
theorem pick_typical (n m : ℕ) [NeZero m] (H : Unit → Unit) (k : Unit) (m₀ : M) (T : ℕ) :
    Pr{let chal ← $ᵗ (M × R → Fin m); let ρs ← $ᵗ (Fin T → R)}[
      ¬ (Pr{let w ← $ᵗ (Fin m)}[(toy n m).PickOpens H k chal m₀ ρs w] =
        ((toy n m).passing H k chal m₀ ρs).card * (m : ℝ≥0∞)⁻¹)] ≤
      ((T * (T - 1) / 2 : ℕ) : ℝ≥0∞) *
        ((Fintype.card R : ℝ≥0∞)⁻¹ + (m : ℝ≥0∞)⁻¹) := by
  refine le_trans ?_ (distinct_answers_typical (R := R) n m H k m₀ T)
  refine prEvent_bind_mono' _ _ _ fun chal _ => prEvent_mono _ _ _ fun ρs hρ => ?_
  exact fun hd => hρ (pick_eq_of_distinct n m H k chal m₀ ρs hd)

end typical

/-- The challenges of the passing rounds, and whether two of them agree, depend on the table only
    at the labels `(m₀, ρs j)` of the rounds. -/
theorem distinctAnswers_congr (n m : ℕ) (H : Unit → Unit) (k : Unit) (m₀ : M) (ρs : Fin T → R)
    {chal chal' : M × R → Fin m} (h : ∀ j, chal' (m₀, ρs j) = chal (m₀, ρs j)) :
    DistinctAnswers n m H k chal' m₀ ρs ↔ DistinctAnswers n m H k chal m₀ ρs := by
  unfold DistinctAnswers
  rw [(toy n m).passing_congr H k m₀ ρs h]
  simp only [h]

theorem answerSet_congr (n m : ℕ) (H : Unit → Unit) (k : Unit) (m₀ : M) (ρs : Fin T → R)
    {chal chal' : M × R → Fin m} (h : ∀ j, chal' (m₀, ρs j) = chal (m₀, ρs j)) :
    answerSet n m H k chal' m₀ ρs = answerSet n m H k chal m₀ ρs := by
  unfold answerSet
  rw [(toy n m).passing_congr H k m₀ ρs h]
  simp only [h]

/-- The run has exactly `q` passing rounds, with different challenges. -/
def ExactlyAnswers (n m : ℕ) (H : Unit → Unit) (k : Unit) (chal : M × R → Fin m) (m₀ : M)
    (ρs : Fin T → R) (q : ℕ) : Prop :=
  DistinctAnswers n m H k chal m₀ ρs ∧ ((toy n m).passing H k chal m₀ ρs).card = q

section label

variable [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType R]

/-- **A pick among `q` different passing answers, in the experiment.** The oracle table and the
    nonces are uniform, `m' ≠ m₀` is another message with any nonce `ρ'`, and its challenge is the
    cell `chal (m', ρ')` of the table. The probability that the run has exactly `q` passing rounds
    with different challenges and that the other message is satisfied by a pick is exactly
    `q * (1 / m)` times the probability of such a run: `ForgerBound.pick_label_le` is attained. -/
theorem pick_label_eq (n m : ℕ) [NeZero m] (H : Unit → Unit) (k : Unit) (m₀ m' : M)
    (hm : m' ≠ m₀) (ρ' : R) (T q : ℕ) :
    Pr{let chal ← $ᵗ (M × R → Fin m); let ρs ← $ᵗ (Fin T → R)}[
      ExactlyAnswers n m H k chal m₀ ρs q ∧
        (toy n m).PickOpens H k chal m₀ ρs (chal (m', ρ'))] =
      Pr{let chal ← $ᵗ (M × R → Fin m); let ρs ← $ᵗ (Fin T → R)}[
        ExactlyAnswers n m H k chal m₀ ρs q] * (q * (m : ℝ≥0∞)⁻¹) := by
  have key : ∀ ρs : Fin T → R,
      Pr{let chal ← $ᵗ (M × R → Fin m)}[ExactlyAnswers n m H k chal m₀ ρs q ∧
        (toy n m).PickOpens H k chal m₀ ρs (chal (m', ρ'))] =
      Pr{let chal ← $ᵗ (M × R → Fin m)}[ExactlyAnswers n m H k chal m₀ ρs q] *
        (q * (m : ℝ≥0∞)⁻¹) := by
    intro ρs
    have hupd (g : M × R → Fin m) (u : Fin m) (j : Fin T) :
        Function.update g (m', ρ') u (m₀, ρs j) = g (m₀, ρs j) :=
      Function.update_of_ne (fun e => hm (congrArg Prod.fst e).symm) _ _
    have h := prEvent_uniformTable_cell_mem (W := Fin m) (m', ρ')
      (fun chal => ExactlyAnswers n m H k chal m₀ ρs q)
      (fun chal => answerSet n m H k chal m₀ ρs) q
      (fun g u => by
        unfold ExactlyAnswers
        rw [distinctAnswers_congr n m H k m₀ ρs (hupd g u),
          (toy n m).passing_congr H k m₀ ρs (hupd g u)])
      (fun g u => answerSet_congr n m H k m₀ ρs (hupd g u))
      (fun g hg => by
        obtain ⟨hd, hc⟩ := hg
        rw [answerSet, Finset.card_image_of_injOn hd, hc])
    rw [Fintype.card_fin] at h
    rw [← h]
    exact prEvent_congr _ _ _ fun chal =>
      and_congr_right fun _ => pickOpens_iff n m H k chal m₀ ρs _
  rw [pr_swap _ _ (fun chal ρs => ExactlyAnswers n m H k chal m₀ ρs q ∧
      (toy n m).PickOpens H k chal m₀ ρs (chal (m', ρ'))),
    pr_swap _ _ (fun chal ρs => ExactlyAnswers n m H k chal m₀ ρs q)]
  refine (prEvent_bind_mul_const _ _ _ (q * (m : ℝ≥0∞)⁻¹) fun ρs _ => ?_).trans (mul_comm _ _)
  rw [key ρs, mul_comm]

/-- **The first passing round, in the experiment.** In the same experiment, the probability that
    the signer answers and that the other message is satisfied by its answer is exactly `1 / m`
    times the probability that the signer answers: `ForgerBound.sign_label_le` is attained. -/
theorem sign_label_eq (n m : ℕ) [NeZero m] (hnm : n ≤ m) (H : Unit → Unit) (k : Unit)
    (m₀ m' : M) (hm : m' ≠ m₀) (ρ' : R) (T : ℕ) :
    Pr{let chal ← $ᵗ (M × R → Fin m); let ρs ← $ᵗ (Fin T → R)}[
      ∃ ρ g, (toy n m).sign H chal k m₀ ρs = some (ρ, g) ∧
        (toy n m).Opens H k g (chal (m', ρ'))] =
      Pr{let chal ← $ᵗ (M × R → Fin m); let ρs ← $ᵗ (Fin T → R)}[
        ∃ ρ g, (toy n m).sign H chal k m₀ ρs = some (ρ, g)] * (m : ℝ≥0∞)⁻¹ := by
  have key : ∀ ρs : Fin T → R,
      Pr{let chal ← $ᵗ (M × R → Fin m)}[∃ ρ g, (toy n m).sign H chal k m₀ ρs = some (ρ, g) ∧
        (toy n m).Opens H k g (chal (m', ρ'))] =
      Pr{let chal ← $ᵗ (M × R → Fin m)}[∃ ρ g, (toy n m).sign H chal k m₀ ρs = some (ρ, g)] *
        (m : ℝ≥0∞)⁻¹ := by
    intro ρs
    have hupd (g : M × R → Fin m) (u : Fin m) (j : Fin T) :
        Function.update g (m', ρ') u (m₀, ρs j) = g (m₀, ρs j) :=
      Function.update_of_ne (fun e => hm (congrArg Prod.fst e).symm) _ _
    have h := prEvent_uniformTable_cell_mem (W := Fin m) (m', ρ')
      (fun chal => ∃ ρ g, (toy n m).sign H chal k m₀ ρs = some (ρ, g))
      (fun chal => ((toy n m).sign H chal k m₀ ρs).map (fun r => Fin.castLE hnm r.2) |>.toFinset) 1
      (fun g u => by simp only [(toy n m).sign_congr H k m₀ ρs (hupd g u)])
      (fun g u => by simp only [(toy n m).sign_congr H k m₀ ρs (hupd g u)])
      (fun g hg => by
        obtain ⟨ρ, g₀, hs⟩ := hg
        simp [hs])
    rw [Fintype.card_fin, Nat.cast_one, one_mul] at h
    rw [← h]
    refine prEvent_congr _ _ _ fun chal => ?_
    rcases hs : (toy n m).sign H chal k m₀ ρs with _ | ⟨ρ, g⟩
    · simp
    · constructor
      · rintro ⟨ρ₁, g₁, h1, ho⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
        refine ⟨⟨ρ, g, rfl⟩, ?_⟩
        simp only [Option.map_some, Option.toFinset_some, Finset.mem_singleton]
        rw [Fin.ext_iff, Fin.val_castLE]
        exact (opens_iff n m H k g _).mp ho
      · rintro ⟨-, hmem⟩
        simp only [Option.map_some, Option.toFinset_some, Finset.mem_singleton] at hmem
        exact ⟨ρ, g, rfl, (opens_iff n m H k g _).mpr (by rw [hmem, Fin.val_castLE])⟩
  rw [pr_swap _ _ (fun chal ρs => ∃ ρ g, (toy n m).sign H chal k m₀ ρs = some (ρ, g) ∧
      (toy n m).Opens H k g (chal (m', ρ'))),
    pr_swap _ _ (fun chal ρs => ∃ ρ g, (toy n m).sign H chal k m₀ ρs = some (ρ, g))]
  refine (prEvent_bind_mul_const _ _ _ (m : ℝ≥0∞)⁻¹ fun ρs _ => ?_).trans (mul_comm _ _)
  rw [key ρs, mul_comm]

end label

end Introspection.Josh.PickToy
