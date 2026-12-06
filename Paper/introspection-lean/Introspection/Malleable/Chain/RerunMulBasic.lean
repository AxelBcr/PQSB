import Introspection.Malleable.Retry
import Introspection.Malleable.Chain.Rerun
import Introspection.Malleable.Chain.RedrawRestrict
import Introspection.Malleable.Chain.RedrawMarginal
import Introspection.Malleable.Chain.RedrawSelect
import Introspection.Malleable.Chain.RedrawCoincide

/-! A whole key built again (PQSB-segwit), with a factor instead of an added
    term: definitions.

    The PQSB-segwit builder refuses a key with two equal commitments, and the user
    runs it again under the same hash functions. `Scheme.withRetry` with
    `acc p = decide (Function.Injective p)` models this, at most `N + 1` runs, the
    last key kept even if it is refused (`Retry.lean`).

    Model. Each run draws the whole key `secrets`, its auxiliary choices included,
    independently of the other runs: the runs are rounds. `rounds secrets n` draws
    `n` rounds up front, the first at index `0`; drawing a round that is never
    looked at changes nothing. The builder keeps the first round whose commitments
    are pairwise distinct, or the last one (`firstAcc`, `selRound`). The rounds form
    one key of `Chain.scheme` with the entries `Fin (E * (T + 1))`, entry `i` of
    round `j` at `Redraw.idx i j` (`flat`, `allSecrets`), so the candidates, the
    tables and the events of `Chain/RedrawBasic.lean` apply with constant selections
    `fun _ => j`. `Program.key` replaces the oracle by uniform links for every
    round and a uniform background table (`allGame`, `Redraw.tableB`). There the
    commitments are the last chain values `Redraw.topsB` when the values below
    them are distinct (`Redraw.DLB`), so the choice of the round reads only last
    links.

    `rhoRound Y E F = (E·(E-1)/2)·F/|Y|` bounds the probability that one round is
    refused: two of its `E` last links, read through maps with fibres of at most
    `F` answers, give the same commitment.

    Proved here: `rounds_resample` (one round may be drawn again), `rounds_apply`
    (one round has the law of `secrets`), `prEvent_retry_rounds` (a run of the
    builder keeps the first accepted round among rounds drawn up front, or the
    last), `firstAcc_succ`, `firstAcc_spec`, `selRound_spec`, `rerunKey_flat`,
    `allGame_congr`, `allGame_le_marginal`, `guess_le` (a secret equals a given
    value with probability at most `ε`), `sum_pow_le`.

    Proof plan of `advantage_rerun_le_mul` (`CommitRevealChainRerun.lean`).
    * `RerunMulRetry`: the builder with `N + 1` runs differs from the one with
      `T + 1` runs, `T ≤ N`, only when the first `T + 1` runs are all refused.
    * `RerunMulIdeal`: the game with `T + 1` runs is `allGame` with the adversary's
      input `inpRun`.
    * A win with an accepted key, or a refused key, is outside `DLB`
      (`RerunMulCoincide`), or has all rounds refused (`RerunMulProduct`), or the
      run against the oracle of the kept round only (`tableJ`) reads a chain point
      of another round (`BadRun`, `RerunMulHidden`), or none of these.
    * In the last case the kept round `k` is the first accepted one and the win is
      a win against round `k` with distinct commitments (`RerunMulRestrict`). The
      refused rounds before `k` cost `rhoRound ^ k` (`RerunMulProduct`), round `k`
      has the law of a key drawn once (`RerunMulMarginal`), and
      `∑ k, rhoRound ^ k ≤ (1 - rhoRound)⁻¹` (`sum_pow_le`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace RerunMul
open Redraw

variable {B D Y : Type} {E T t L : ℕ}

/-! ## Rounds -/

/-- `n` independent draws of the secrets, the first one at index `0`. -/
def rounds (secrets : ProbComp (Fin E → B)) : (n : ℕ) → ProbComp (Fin n → Fin E → B)
  | 0 => pure fun i => i.elim0
  | n + 1 => do
    let x ← secrets
    let xs ← rounds secrets n
    return (Fin.cons x xs : Fin (n + 1) → Fin E → B)

/-- One more round is drawn first, at index `0`. -/
theorem rounds_succ (secrets : ProbComp (Fin E → B)) (n : ℕ) :
    rounds secrets (n + 1) = secrets >>= fun x => rounds secrets n >>= fun xs =>
      pure (Fin.cons x xs : Fin (n + 1) → Fin E → B) :=
  rfl

/-- Round `j` may be drawn again, independently of the others. -/
theorem rounds_resample (secrets : ProbComp (Fin E → B)) :
    ∀ (n : ℕ) (j : Fin n) (F : (Fin n → Fin E → B) → ProbComp Prop),
      prEvent (rounds secrets n >>= F) =
        prEvent (secrets >>= fun u => rounds secrets n >>= fun xs =>
          F (Function.update xs j u))
  | 0, j, _ => j.elim0
  | n + 1, j, F => by
    simp only [rounds, bind_assoc, pure_bind]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.update_cons_zero]
      refine CommitReveal.prEvent_bind_congr' _ _ _ fun u => ?_
      exact (OracleComp.prEvent_bind_const _ _).symm
    | succ j =>
      simp only [← Fin.cons_update]
      rw [prEvent_bind_bind_swap secrets secrets]
      refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
      exact rounds_resample secrets n j fun xs => F (Fin.cons x xs)

/-- An event of round `j` alone has its probability under `secrets`. -/
theorem rounds_apply (secrets : ProbComp (Fin E → B)) {n : ℕ} (j : Fin n)
    (G : (Fin E → B) → ProbComp Prop) :
    prEvent (rounds secrets n >>= fun xs => G (xs j)) = prEvent (secrets >>= G) := by
  rw [rounds_resample secrets n j]
  simp only [Function.update_self]
  exact CommitReveal.prEvent_bind_congr' _ _ _ fun u => OracleComp.prEvent_bind_const _ _

/-- The round of a candidate. -/
def rnd (k : Fin (E * (T + 1))) : Fin (T + 1) := (finProdFinEquiv.symm k).2

@[simp] theorem rnd_idx (i : Fin E) (j : Fin (T + 1)) : rnd (idx i j) = j := by
  simp [rnd, idx]

/-- The rounds as one key: entry `i` of round `j` is the candidate `idx i j`. -/
def flat {α : Type} (xs : Fin (T + 1) → Fin E → α) : Fin (E * (T + 1)) → α :=
  fun k => xs (rnd k) (ent k)

@[simp] theorem flat_idx {α : Type} (xs : Fin (T + 1) → Fin E → α) (i : Fin E)
    (j : Fin (T + 1)) : flat xs (idx i j) = xs j i := by
  simp [flat]

/-- Round `j` of the key of all rounds. -/
@[simp] theorem pick_flat {α : Type} (xs : Fin (T + 1) → Fin E → α) (j : Fin (T + 1)) :
    pick (flat xs) (fun _ => j) = xs j :=
  funext fun i => by simp [pick]

/-- The secrets of `T + 1` rounds as one key. -/
def allSecrets (secrets : ProbComp (Fin E → B)) : ProbComp (Fin (E * (T + 1)) → B) :=
  flat <$> rounds secrets (T + 1)

/-! ## The round that the builder keeps -/

/-- The first index that `acc` accepts, or the last one. -/
def firstAcc (acc : Fin (T + 1) → Bool) : Fin (T + 1) :=
  ((List.finRange (T + 1)).find? acc).getD (Fin.last T)

/-- With one more index, the first one is tried first. -/
theorem firstAcc_succ (acc : Fin (T + 1 + 1) → Bool) :
    firstAcc acc = if acc 0 then 0 else (firstAcc fun j : Fin (T + 1) => acc j.succ).succ := by
  unfold firstAcc
  rw [List.finRange_succ, List.find?_cons]
  cases h0 : acc 0
  · simp only [Bool.false_eq_true, ↓reduceIte, List.find?_map, Function.comp_def]
    cases (List.finRange (T + 1)).find? fun j => acc j.succ with
    | none => simp
    | some j => simp
  · rfl

/-- When some index is accepted, `firstAcc` is accepted and every earlier index is not. -/
theorem firstAcc_spec (acc : Fin (T + 1) → Bool) {j : Fin (T + 1)} (hj : acc j = true) :
    acc (firstAcc acc) = true ∧ ∀ j' < firstAcc acc, acc j' = false := by
  obtain ⟨j0, hf, hp, hlt⟩ := find_finRange acc hj
  simp only [firstAcc, hf, Option.getD_some]
  exact ⟨hp, hlt⟩

/-- `retry T` with keys `κ x`, `x ← secrets`, keeps the first accepted key among `T + 1`
    rounds drawn up front, or the last one. -/
theorem prEvent_retry_rounds {K : Type} (secrets : ProbComp (Fin E → B))
    (κ : (Fin E → B) → K) (acc : K → Bool) (g : K → ProbComp Prop) :
    ∀ T : ℕ, prEvent (retry T (secrets >>= fun x => pure (κ x)) acc >>= g) =
      prEvent (rounds secrets (T + 1) >>= fun xs =>
        g (κ (xs (firstAcc fun j => acc (κ (xs j))))))
  | 0 => by
    simp only [retry, rounds, bind_assoc, pure_bind]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
    have h0 : ∀ j : Fin (0 + 1), j = 0 := fun j => Fin.ext (by have := j.isLt; omega)
    rw [h0 (firstAcc _), Fin.cons_zero]
  | T + 1 => by
    rw [rounds_succ]
    simp only [retry, bind_assoc, pure_bind]
    refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
    simp only [firstAcc_succ, Fin.cons_zero, Fin.cons_succ]
    cases acc (κ x)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact prEvent_retry_rounds secrets κ acc g T
    · simp only [↓reduceIte, pure_bind]
      exact (OracleComp.prEvent_bind_const _ _).symm

section select
variable [DecidableEq B]

/-- The round kept for the commitments `com i j` of entry `i` in round `j`: the first
    round with pairwise distinct commitments, or the last one. -/
def selRound (com : Fin E → Fin (T + 1) → B) : Fin (T + 1) :=
  firstAcc fun j => decide (Function.Injective fun i => com i j)

/-- When some round has distinct commitments, the kept round has them and every
    earlier round has not. -/
theorem selRound_spec (com : Fin E → Fin (T + 1) → B)
    (h : ∃ j, Function.Injective fun i => com i j) :
    (Function.Injective fun i => com i (selRound com)) ∧
      ∀ j < selRound com, ¬ Function.Injective fun i => com i j := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨h1, h2⟩ := firstAcc_spec (fun j => decide (Function.Injective fun i => com i j))
    (decide_eq_true hj)
  exact ⟨of_decide_eq_true h1, fun j' hj' => of_decide_eq_false (h2 j' hj')⟩

end select

section key
variable (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  [DecidableEq B]

/-- The key that the builder, run at most `T + 1` times, returns under the oracle `H`
    from the secrets `x` of all rounds. -/
def rerunKey (H : D → Y) (x : Fin (E * (T + 1)) → B) : (Fin E → B) × (Fin E → B) :=
  (pick x fun _ => selRound (comOf len enc dec H x),
    pkOf len enc dec H (pick x fun _ => selRound (comOf len enc dec H x)))

/-- The key of the rounds `xs`: the first round with distinct commitments, or the last. -/
theorem rerunKey_flat (H : D → Y) (xs : Fin (T + 1) → Fin E → B) :
    rerunKey len enc dec H (flat xs) =
      (xs (firstAcc fun j => decide (Function.Injective (pkOf len enc dec H (xs j)))),
        pkOf len enc dec H
          (xs (firstAcc fun j => decide (Function.Injective (pkOf len enc dec H (xs j)))))) := by
  have hc : ∀ j, (fun i => comOf len enc dec H (flat xs) i j) = pkOf len enc dec H (xs j) :=
    fun j => funext fun i => by simp [comOf, pkOf]
  simp only [rerunKey, selRound, hc, pick_flat]

end key

/-! ## The ideal game of all rounds -/

section game
variable [Fintype D] [SampleableType Y]

/-- The ideal game of the key of all rounds: the secrets, their uniform links, the
    background table, and the tree that the adversary draws from its input `inp`. -/
noncomputable def allGame (secrets : ProbComp (Fin E → B))
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (inp : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) → Fin E → B) :
    ProbComp ((Fin (E * (T + 1)) → B) × (Fin (E * (T + 1)) → Fin L → Y) × (D → Y) ×
      Tree D Y (Sel E) B t) := do
  let x ← allSecrets (T := T) secrets
  let ℓ ← $ᵗ (Fin (E * (T + 1)) → Fin L → Y)
  let g ← $ᵗ (D → Y)
  let a ← adv (inp x ℓ g)
  return (x, ℓ, g, a)

/-- Changing the adversary's input where the condition `C` holds does not change
    the probability of an event inside `C`. -/
theorem allGame_congr (secrets : ProbComp (Fin E → B))
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (inp inp' : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) →
      Fin E → B)
    (C : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) → Prop)
    (h : ∀ x ℓ g, C x ℓ g → inp x ℓ g = inp' x ℓ g)
    (P : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) →
      Tree D Y (Sel E) B t → Prop) :
    Pr{let w ← allGame secrets adv inp}[C w.1 w.2.1 w.2.2.1 ∧ P w.1 w.2.1 w.2.2.1 w.2.2.2] =
      Pr{let w ← allGame secrets adv inp'}[C w.1 w.2.1 w.2.2.1 ∧ P w.1 w.2.1 w.2.2.1 w.2.2.2] := by
  classical
  simp only [allGame, prEvent_norm]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun ℓ => ?_
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun g => ?_
  by_cases hc : C x ℓ g
  · rw [h x ℓ g hc]
  · simp [hc]

/-- An event of the secrets and the links has in `allGame` at most its probability
    over the secrets and the links. -/
theorem allGame_le_marginal (secrets : ProbComp (Fin E → B))
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (inp : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) → Fin E → B)
    (P : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → Prop) :
    Pr{let w ← allGame secrets adv inp}[P w.1 w.2.1] ≤
      Pr{let x ← allSecrets (T := T) secrets; let ℓ ← $ᵗ (Fin (E * (T + 1)) → Fin L → Y)}[
        P x ℓ] := by
  classical
  simp only [allGame, prEvent_norm]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun x _ => ?_
  conv_rhs => rw [← bind_pure_comp]
  refine CommitReveal.prEvent_bind_mono _ _ _ fun ℓ _ => ?_
  by_cases h : P x ℓ
  · exact le_of_le_of_eq (prEvent_le_one _) (by simp [h])
  · simp [h]

end game

/-! ## The events of the proof -/

section events
variable [DecidableEq D] (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  [DecidableEq B] (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The adversary's input in the ideal game of the builder: the commitments of the
    key that it returns under `tableB`. -/
def inpRun (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) :
    Fin E → B :=
  (rerunKey len enc dec (tableB len enc dec x ℓ g) x).2

/-- The commitments, under `tableJ`, of the round kept from the last chain values. -/
def inpRound (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) :
    Fin E → B :=
  inpSel len enc dec (fun _ => selRound (topsB len dec x ℓ)) x ℓ g

/-- The adversary wins against the key that the builder returns, in the ideal game. -/
def WinRun (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y)
    (a : Tree D Y (Sel E) B t) : Prop :=
  wins (scheme len enc dec secrets allowed adm ht) (tableB len enc dec x ℓ g)
    (rerunKey len enc dec (tableB len enc dec x ℓ g) x) a

/-- The key that the builder returns has pairwise distinct commitments. -/
def AccRun (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) :
    Prop :=
  Function.Injective (inpRun len enc dec x ℓ g)

/-- Every round has two equal last chain values. -/
def AllRefused (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y) : Prop :=
  ∀ j, ¬ Function.Injective fun i => topsB len dec x ℓ i j

/-- Every round before `k` has two equal last chain values. -/
def RefusedBefore (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y)
    (k : Fin (T + 1)) : Prop :=
  ∀ j < k, ¬ Function.Injective fun i => topsB len dec x ℓ i j

/-- The adversary wins against the candidates selected by `J`, under `tableJ J`: the
    event of the ideal game of the key drawn once, at `pick x J`, `pick ℓ J`. -/
def WinRound (J : Fin E → Fin (T + 1)) (x : Fin (E * (T + 1)) → B)
    (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  wins (scheme len enc dec secrets allowed adm ht) (tableJ len enc dec J x ℓ g)
    (pick x J, inpSel len enc dec J x ℓ g) a

/-- The run against `tableJ J`, or the verification of its output, evaluates a chain
    point, below the commitment, of a candidate that `J` does not select. -/
def BadRound (J : Fin E → Fin (T + 1)) (x : Fin (E * (T + 1)) → B)
    (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  (∃ y ∈ advQueries len enc dec secrets allowed adm ht (pick x J) (pick ℓ J) g a,
      Hidden len enc dec J x ℓ y) ∨
    ∃ n s τ, outcome len enc dec secrets allowed adm ht (pick x J) (pick ℓ J) g a =
      some (n, s, τ) ∧
      ∃ y, VerPt len enc dec (tableJ len enc dec J x ℓ g) n s y ∧ Hidden len enc dec J x ℓ y

/-- `BadRound` for the round kept from the last chain values. -/
def BadRun (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y)
    (a : Tree D Y (Sel E) B t) : Prop :=
  BadRound len enc dec secrets allowed adm ht (fun _ => selRound (topsB len dec x ℓ)) x ℓ g a

/-- The event of the ideal game of a key drawn once: a win with distinct commitments. -/
def WinOnce (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) :
    Prop :=
  wins (scheme len enc dec secrets allowed adm ht) (table len enc dec x ℓ g)
      (x, pkOf len enc dec (table len enc dec x ℓ g) x) a ∧
    Function.Injective (pkOf len enc dec (table len enc dec x ℓ g) x)

end events

/-- `ρ = (E·(E-1)/2)·F/|Y|`: two of `E` values, each read from its own uniform answer
    through a map with fibres of at most `F` answers, agree with at most this
    probability. -/
noncomputable def rhoRound (Y : Type) [Fintype Y] (E F : ℕ) : ℝ≥0∞ :=
  ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) * F / Fintype.card Y

/-! ## Numbers -/

/-- A secret equals a given value with probability at most `ε`. -/
theorem guess_le [Fintype B] {secrets : ProbComp (Fin E → B)} {ε : ℝ≥0∞}
    (hε : CommitReveal.GuessBound secrets ε) (e : Fin E) (v : B) :
    Pr{let x ← secrets}[x e = v] ≤ ε := by
  have h := CommitReveal.guess_option_le secrets e ε (hε e) (fun _ => pure (some v))
    (fun _ _ => rfl)
  have h1 : Pr{let x ← secrets; let o ← (pure (some v) : ProbComp (Option B))}[
      o = some (x e)] = Pr{let x ← secrets}[x e = v] := by
    simp only [prEvent_norm]
    exact prEvent_congr _ _ _ fun x => by simp [eq_comm]
  rw [h1] at h
  exact h.trans (by
    calc ε * _ ≤ ε * 1 := by gcongr; exact prEvent_le_one _
      _ = ε := mul_one ε)

/-- The reweighting factors of the rounds summed over the kept round. -/
theorem sum_pow_le (ρ : ℝ≥0∞) : ∑ k : Fin (T + 1), ρ ^ (k : ℕ) ≤ (1 - ρ)⁻¹ := by
  rw [← ENNReal.tsum_geometric, Fin.sum_univ_eq_sum_range (fun n => ρ ^ n)]
  exact sum_le_tsum _

end RerunMul

end Introspection.Malleable.Chain
