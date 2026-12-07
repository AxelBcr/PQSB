import Introspection.Malleable.CommitRevealChain
import Introspection.Malleable.Chain.AliasBasic

/-! Secrets drawn again (the paper's lemma `lem:redraw`, appendix `app:redraw`):
    definitions.

    The PQSB-legacy builder draws the secrets one at a time, in the order of the
    entries, under fixed hash functions. It draws a secret again while its
    commitment lies in a fixed set `Dset` (the 20-byte strings that parse as a
    strict DER signature) or equals the commitment of an earlier secret.

    Model. Key generation makes auxiliary choices `a ← aux` that are never drawn
    again, then a uniform seed `r k : R` for each of `T + 1` candidates of each
    entry. Candidate `j` of entry `i` is the secret `f a i (r (idx i j))`; its
    commitment is `walk H i 0 (len i)` of it. For each entry in order, the builder
    keeps the first candidate that is not refused (`Rej`): its commitment is not in
    `Dset` and differs from the commitments kept for the earlier entries (`sel`).
    When all `T + 1` candidates are refused it keeps the last one. Drawing every
    candidate at the start changes nothing, since a candidate that is not looked at
    is not used; for the real builder's lazy draws this is `Unbounded.prEvent_drawUpTo`
    (`Chain/RealLazy.lean`). The real builder has no limit on the draws; it agrees with
    this one unless some secret is refused `T + 1` times (`Exhausted`), and
    `Unbounded.advantageReal_redraw_le` (`CommitRevealChainReal.lean`) bounds its advantage.

    The `E·(T+1)` candidates form a key of `Chain.scheme` with the entries
    `Fin (E * (T + 1))` (`idx`, `ent`, `lenB`, `encB`, `decB`, `bigSecrets`), so
    `Program.key`, the identity behind `experiment_eq_ideal`, replaces the oracle by
    uniform links `ℓ` for every candidate and a uniform background table `g`
    (`bigGame`, `tableB`). There the commitments are the last chain values `topsB`
    when the values below them are distinct (`DLB`), so the selection reads only the
    last links of the candidates.

    Facts shared by the proof files: `idx_inj`, `walk_big` (a candidate walks the
    chain of its entry), `chainVal_pick` (the chain values of the selected
    candidates), `topsB_eq` (a commitment is a last link), `bigGame_congr` (the
    adversary's input may change where it is not read) and `run_deployed`,
    `wins_deployed` (the deployed scheme runs and wins as the chain scheme).

    `oneShot` draws each secret once; `advantageDistinct` of the chain scheme with
    these secrets is the paper's `Adv_1`. `rho Y Dset F i = (|Dset| + i)·F/|Y|`
    bounds the probability that a commitment read from a fresh last link (fibres of
    at most `F` answers) is refused for entry `i`.

    With alias openings (`Chain/AliasBasic.lean`): `deployedA` is `deployed` with the
    verification and the variants of `schemeA`; `WinFullA`, `WinSelA`, `WinOneA` are the
    events of the proof; `AliasHidT` is the event that an alias point of the output is a
    chain point of a candidate that is not selected (`aliasPts`), the alias analogue of
    `BadT`. `advantage_deployed_le_deployedA`: the alias openings only help the
    adversary. `advantage_deployedA_eq`: the game against `deployedA` is the ideal game
    of all candidates (`Program.key`). `aliasHidT_none`: without aliases `AliasHidT` has
    probability `0`.

    Proof plan of `advantage_redrawA_le_hid` (`CommitRevealChainRedraw.lean`), whose case
    `Alias.none` is `advantage_redraw_le`.
    * `advantage_deployedA_eq`: the advantage against `deployedA` is the probability of
      `WinFullA` in `bigGame inpDep`.
    * A win is outside `DLB` (`RedrawCoincide`), or some secret is exhausted
      (`RedrawExhaust`), or the run against the oracle of the selected candidates
      only (`tableJ`) reads a chain point of a candidate that is not selected
      (`BadT`, `RedrawHidden`), or an alias point of its output is such a point
      (`AliasHidT`), or none of these.
    * In the last case the selection `jv` accepts each selected candidate after
      refusing the earlier ones (`RedrawSelect`), and the win is a win against
      `tableJ jv` with distinct commitments (`RedrawRestrict`, `AliasRestrict`). The
      refused candidates' last links are independent of everything else: probability at
      most `∏ i, rho i ^ jv i` (`RedrawExhaust`). The selected candidates have the
      law of a key drawn once (`RedrawMarginal`), and the sum over `jv` is at most
      `(∏ i, (1 - rho i))⁻¹` (`RedrawSelect`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Redraw

variable {A R B D Y : Type} {E T t L : ℕ}

/-! ## Candidates -/

/-- Candidate `j` of entry `i`, as an entry of the key of all candidates. -/
def idx (i : Fin E) (j : Fin (T + 1)) : Fin (E * (T + 1)) := finProdFinEquiv (i, j)

/-- The entry of a candidate. -/
def ent (k : Fin (E * (T + 1))) : Fin E := (finProdFinEquiv.symm k).1

@[simp] theorem ent_idx (i : Fin E) (j : Fin (T + 1)) : ent (idx i j) = i := by
  simp [ent, idx]

/-- Two candidates are the same exactly when their entries and indices are. -/
@[simp] theorem idx_inj {i i' : Fin E} {j j' : Fin (T + 1)} :
    idx i j = idx i' j' ↔ i = i' ∧ j = j' := by
  simp only [idx, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]

/-- The values of the candidates that the selection `J` keeps. -/
def pick {α : Type} (v : Fin (E * (T + 1)) → α) (J : Fin E → Fin (T + 1)) : Fin E → α :=
  fun i => v (idx i (J i))

section maps
variable (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)

/-- A candidate has the chain length of its entry. -/
def lenB : Fin (E * (T + 1)) → ℕ := fun k => len (ent k)

/-- A candidate has the encodings of its entry. -/
def encB : Fin (E * (T + 1)) → ℕ → B → D := fun k => enc (ent k)

/-- A candidate reads answers as its entry does. -/
def decB : Fin (E * (T + 1)) → ℕ → Y → B := fun k => dec (ent k)

/-- A candidate walks the chain of its entry. -/
theorem walk_big (H : D → Y) (k : Fin (E * (T + 1))) (d j : ℕ) (b : B) :
    walk (encB enc) (decB dec) H k d j b = walk enc dec H (ent k) d j b := by
  induction j with
  | zero => rfl
  | succ j ih => rw [walk_succ, walk_succ, ih]; rfl

/-- The chain values of the selected candidates are those of the key of all candidates. -/
theorem chainVal_pick (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y)
    (J : Fin E → Fin (T + 1)) (i : Fin E) (d : ℕ) :
    chainVal dec (pick x J) (pick ℓ J) i d = chainVal (decB dec) x ℓ (idx i (J i)) d := by
  cases d with
  | zero => rfl
  | succ d => simp [chainVal, pick, decB]

end maps

variable [SampleableType R]

/-- All candidates: the auxiliary choices, then a uniform seed for each candidate. -/
noncomputable def bigSecrets (aux : ProbComp A) (f : A → Fin E → R → B) :
    ProbComp (Fin (E * (T + 1)) → B) := do
  let a ← aux
  let r ← $ᵗ (Fin (E * (T + 1)) → R)
  return fun k => f a (ent k) (r k)

/-- A key drawn once: the auxiliary choices, then one uniform seed per entry. -/
noncomputable def oneShot (aux : ProbComp A) (f : A → Fin E → R → B) : ProbComp (Fin E → B) := do
  let a ← aux
  let r ← $ᵗ (Fin E → R)
  return fun i => f a i (r i)

/-! ## The selection -/

section select
variable (Dset : Finset B) [DecidableEq B]

/-- Candidate `j` of entry `i` is refused, for the commitments `com` and the
    candidates `J` kept for the earlier entries: its commitment lies in `Dset` or
    equals the commitment kept for an earlier entry. -/
def Rej (com : Fin E → Fin (T + 1) → B) (J : Fin E → Fin (T + 1)) (i : Fin E)
    (j : Fin (T + 1)) : Prop :=
  com i j ∈ Dset ∨ ∃ i', i' < i ∧ com i j = com i' (J i')

/-- The candidate kept for entry `i`: the first one that is not refused, given the
    commitments `prev` kept for the earlier entries, or the last one if all are
    refused. -/
def sel (com : Fin E → Fin (T + 1) → B) (i : Fin E) : Fin (T + 1) :=
  let prev : List B := (List.finRange E).filterMap fun i' =>
    if _h : i' < i then some (com i' (sel com i')) else none
  ((List.finRange (T + 1)).find? fun j =>
    !(decide (com i j ∈ Dset) || decide (com i j ∈ prev))).getD (Fin.last T)
termination_by i.val
decreasing_by assumption

/-- Some entry has all its candidates refused. -/
def Exhausted (com : Fin E → Fin (T + 1) → B) : Prop :=
  ∃ i, ∀ j, Rej Dset com (sel Dset com) i j

/-- Every candidate before the one that `J` keeps is refused. -/
def RejAll (com : Fin E → Fin (T + 1) → B) (J : Fin E → Fin (T + 1)) : Prop :=
  ∀ i j, j < J i → Rej Dset com J i j

/-- `J` is a run of the builder: it refuses the candidates before the ones it
    keeps, and keeps candidates that are not refused. -/
def Accepts (com : Fin E → Fin (T + 1) → B) (J : Fin E → Fin (T + 1)) : Prop :=
  RejAll Dset com J ∧ ∀ i, ¬ Rej Dset com J i (J i)

end select

/-! ## The deployed scheme -/

section deployed
variable (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (Dset : Finset B) [DecidableEq B]

/-- The commitments of the candidates under the oracle `H`. -/
def comOf (H : D → Y) (x : Fin (E * (T + 1)) → B) : Fin E → Fin (T + 1) → B :=
  fun i j => walk enc dec H i 0 (len i) (x (idx i j))

/-- The key that the builder returns from the candidates `x`. -/
noncomputable def deployedKey (H : D → Y) (x : Fin (E * (T + 1)) → B) :
    (Fin E → B) × (Fin E → B) :=
  (pick x (sel Dset (comOf len enc dec H x)),
    pkOf len enc dec H (pick x (sel Dset (comOf len enc dec H x))))

/-- The chain scheme with the PQSB-legacy builder, `T + 1` draws per secret.
    Signing, verification and the variants are those of `Chain.scheme`. -/
noncomputable def deployed (aux : ProbComp A) (f : A → Fin E → R → B)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme D Y ((Fin E → B) × (Fin E → B)) (Fin E → B) (Sel E) B t :=
  { scheme len enc dec (oneShot aux f) allowed adm ht with
    keygen := fun H => do
      let x ← bigSecrets (T := T) aux f
      return deployedKey len enc dec Dset H x }

end deployed

/-! ## The ideal game of all candidates -/

section game
variable [Fintype D] [SampleableType Y]

/-- The ideal game of the key of all candidates: the candidates, their uniform
    links, the background table, and the tree that the adversary draws from its
    input `inp`. -/
noncomputable def bigGame (aux : ProbComp A) (f : A → Fin E → R → B)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (inp : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) → Fin E → B) :
    ProbComp ((Fin (E * (T + 1)) → B) × (Fin (E * (T + 1)) → Fin L → Y) × (D → Y) ×
      Tree D Y (Sel E) B t) := do
  let x ← bigSecrets aux f
  let ℓ ← $ᵗ (Fin (E * (T + 1)) → Fin L → Y)
  let g ← $ᵗ (D → Y)
  let a ← adv (inp x ℓ g)
  return (x, ℓ, g, a)

/-- Changing the adversary's input where the condition `C` holds does not change
    the probability of an event inside `C`. -/
theorem bigGame_congr (aux : ProbComp A) (f : A → Fin E → R → B)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t)
    (inp inp' : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) →
      Fin E → B)
    (C : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) → Prop)
    (h : ∀ x ℓ g, C x ℓ g → inp x ℓ g = inp' x ℓ g)
    (P : (Fin (E * (T + 1)) → B) → (Fin (E * (T + 1)) → Fin L → Y) → (D → Y) →
      Tree D Y (Sel E) B t → Prop) :
    Pr{let w ← bigGame aux f adv inp}[C w.1 w.2.1 w.2.2.1 ∧ P w.1 w.2.1 w.2.2.1 w.2.2.2] =
      Pr{let w ← bigGame aux f adv inp'}[C w.1 w.2.1 w.2.2.1 ∧ P w.1 w.2.1 w.2.2.1 w.2.2.2] := by
  classical
  simp only [bigGame, prEvent_norm]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun ℓ => ?_
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun g => ?_
  by_cases hc : C x ℓ g
  · rw [h x ℓ g hc]
  · simp [hc]

end game

/-! ## The events of the proof -/

section events
variable [DecidableEq D] (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (Dset : Finset B) [DecidableEq B] (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The oracle of the ideal game of all candidates. -/
def tableB (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) :
    D → Y :=
  table (lenB len) (encB enc) (decB dec) x ℓ g

/-- The oracle with only the chains of the candidates selected by `J` programmed. -/
def tableJ (J : Fin E → Fin (T + 1)) (x : Fin (E * (T + 1)) → B)
    (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) : D → Y :=
  table len enc dec (pick x J) (pick ℓ J) g

/-- The last chain values of the candidates: their commitments under `tableB`
    when the values below the commitments are distinct. -/
def topsB (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y) :
    Fin E → Fin (T + 1) → B :=
  fun i j => chainVal (decB dec) x ℓ (idx i j) (len i)

omit [DecidableEq B] in
/-- The commitment of a candidate with a link is its last link, read through the
    last map of its entry. -/
theorem topsB_eq {x : Fin (E * (T + 1)) → B} {ℓ : Fin (E * (T + 1)) → Fin L → Y} {i : Fin E}
    {j : Fin (T + 1)} {m : ℕ} (hm : len i = m + 1) (hmL : m < L) :
    topsB len dec x ℓ i j = dec i m (ℓ (idx i j) ⟨m, hmL⟩) := by
  simp only [topsB, hm, chainVal, hmL, ↓reduceDIte, decB, ent_idx]

/-- The chain values of all candidates below the commitments are pairwise distinct. -/
def DLB (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y) : Prop :=
  DistinctLow (lenB len) (decB dec) x ℓ

/-- The adversary's input in the ideal game of the deployed scheme. -/
noncomputable def inpDep (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y)
    (g : D → Y) : Fin E → B :=
  (deployedKey len enc dec Dset (tableB len enc dec x ℓ g) x).2

/-- The commitments of the candidates selected by `J` under `tableJ J`. -/
def inpSel (J : Fin E → Fin (T + 1)) (x : Fin (E * (T + 1)) → B)
    (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) : Fin E → B :=
  pkOf len enc dec (tableJ len enc dec J x ℓ g) (pick x J)

/-- `inpSel` for the selection made from the last chain values. -/
noncomputable def inpJ (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y)
    (g : D → Y) : Fin E → B :=
  inpSel len enc dec (sel Dset (topsB len dec x ℓ)) x ℓ g

/-- The commitments of the selected candidates under `tableJ J` are pairwise distinct. -/
def InjSel (J : Fin E → Fin (T + 1)) (x : Fin (E * (T + 1)) → B)
    (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) : Prop :=
  Function.Injective (inpSel len enc dec J x ℓ g)

/-- `y` is a chain point, below the commitment, of a candidate that `J` does not select. -/
def Hidden (J : Fin E → Fin (T + 1)) (x : Fin (E * (T + 1)) → B)
    (ℓ : Fin (E * (T + 1)) → Fin L → Y) (y : D) : Prop :=
  ∃ i j d, j ≠ J i ∧ d < len i ∧ enc i d (chainVal (decB dec) x ℓ (idx i j) d) = y

/-- `y` is a point that the verification of the output `(n, s)` evaluates under `H`. -/
def VerPt (H : D → Y) (n : Fin t → Sel E) (s : Fin t → B) (y : D) : Prop :=
  ∃ c j, j < len (n c).1 - (n c).2 ∧
    enc (n c).1 ((n c).2 + j) (walk enc dec H (n c).1 (n c).2 j (s c)) = y

/-- The run against `tableJ J`, or the verification of its output, evaluates a
    chain point of a candidate that `J` does not select. -/
def BadJ (J : Fin E → Fin (T + 1)) (x : Fin (E * (T + 1)) → B)
    (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  (∃ y ∈ advQueries len enc dec (oneShot aux f) allowed adm ht (pick x J) (pick ℓ J) g a,
      Hidden len enc dec J x ℓ y) ∨
    ∃ n s τ, outcome len enc dec (oneShot aux f) allowed adm ht (pick x J) (pick ℓ J) g a =
      some (n, s, τ) ∧
      ∃ y, VerPt len enc dec (tableJ len enc dec J x ℓ g) n s y ∧ Hidden len enc dec J x ℓ y

/-- `BadJ` for the selection made from the last chain values. -/
noncomputable def BadT (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y)
    (g : D → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  BadJ len enc dec aux f allowed adm ht (sel Dset (topsB len dec x ℓ)) x ℓ g a

end events

/-- `ρ_i = (|Dset| + i)·F/|Y|`: a value read from a uniform answer through a map
    with fibres of at most `F` answers lies in a set of `|Dset| + i` values with at
    most this probability. -/
noncomputable def rho (Y : Type) [Fintype Y] (Dset : Finset B) (F : ℕ) (i : Fin E) : ℝ≥0∞ :=
  ((Dset.card + (i : ℕ) : ℕ) : ℝ≥0∞) * F / Fintype.card Y

/-! ## Runs of the deployed scheme -/

section runs
variable [DecidableEq B] (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (Dset : Finset B) (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The deployed scheme runs as the chain scheme. -/
theorem run_deployed (H : D → Y) (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t)
    (τ : Requests (Sel E) B t) :
    run (deployed (T := T) len enc dec Dset aux f allowed adm ht) H k a τ =
      run (scheme len enc dec (oneShot aux f) allowed adm ht) H k a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query y next ih => simp only [run]; exact ih _ _
  | request i n next ih =>
    simp only [run]
    rw [ih]
    rfl

/-- The deployed scheme wins as the chain scheme. -/
theorem wins_deployed (H : D → Y) (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t) :
    wins (deployed (T := T) len enc dec Dset aux f allowed adm ht) H k a =
      wins (scheme len enc dec (oneShot aux f) allowed adm ht) H k a := by
  simp only [wins, run_deployed]
  rfl

end runs

end Redraw

/-! ## Secrets drawn again, with alias openings -/

namespace Redraw

variable {A R B D Y : Type} {E T t L : ℕ} [SampleableType R]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (al : Alias E B D Y) (Dset : Finset B) [DecidableEq B]

/-- `Redraw.deployed` with the alias openings: the builder that draws the secrets again,
    with the verification and the variants of `schemeA`. -/
noncomputable def deployedA (aux : ProbComp A) (f : A → Fin E → R → B)
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme D Y ((Fin E → B) × (Fin E → B)) (Fin E → B) (Sel E) B t :=
  { schemeA len enc dec al (oneShot aux f) allowed adm ht with
    keygen := fun H => do
      let x ← bigSecrets (T := T) aux f
      return deployedKey len enc dec Dset H x }

section events
variable [DecidableEq D] (aux : ProbComp A) (f : A → Fin E → R → B)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The adversary wins against the deployed key in the ideal game, alias openings allowed. -/
noncomputable def WinFullA (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y)
    (g : D → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  wins (deployedA (T := T) len enc dec al Dset aux f allowed adm ht) (tableB len enc dec x ℓ g)
    (deployedKey len enc dec Dset (tableB len enc dec x ℓ g) x) a

/-- The adversary wins against the candidates selected by `J`, under `tableJ J`, alias
    openings allowed. -/
def WinSelA (J : Fin E → Fin (T + 1)) (x : Fin (E * (T + 1)) → B)
    (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  wins (schemeA len enc dec al (oneShot aux f) allowed adm ht) (tableJ len enc dec J x ℓ g)
    (pick x J, inpSel len enc dec J x ℓ g) a

/-- The event of the ideal game of a key drawn once: a win with distinct commitments,
    alias openings allowed. -/
def WinOneA (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) :
    Prop :=
  wins (schemeA len enc dec al (oneShot aux f) allowed adm ht) (table len enc dec x ℓ g)
      (x, pkOf len enc dec (table len enc dec x ℓ g) x) a ∧
    Function.Injective (pkOf len enc dec (table len enc dec x ℓ g) x)

/-- The points that the verification of the output `(n, s)` evaluates for its alias openings:
    the alias point of each component at the depth of its commitment, for an entry that has an
    alias. -/
def aliasPts (n : Fin t → Sel E) (s : Fin t → B) : List D :=
  (List.finRange t).filterMap fun c =>
    if (n c).2 = len (n c).1 ∧ al.has (n c).1 = true then some (al.enc (n c).1 (s c)) else none

/-- The run against `tableJ J` outputs an alias point that is a chain point, below the
    commitment, of a candidate that `J` does not select. -/
def AliasHidJ (J : Fin E → Fin (T + 1)) (x : Fin (E * (T + 1)) → B)
    (ℓ : Fin (E * (T + 1)) → Fin L → Y) (g : D → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  ∃ n s τ, outcome len enc dec (oneShot aux f) allowed adm ht (pick x J) (pick ℓ J) g a =
      some (n, s, τ) ∧ ∃ y ∈ aliasPts len al n s, Hidden len enc dec J x ℓ y

/-- `AliasHidJ` for the selection made from the last chain values. -/
noncomputable def AliasHidT (x : Fin (E * (T + 1)) → B) (ℓ : Fin (E * (T + 1)) → Fin L → Y)
    (g : D → Y) (a : Tree D Y (Sel E) B t) : Prop :=
  AliasHidJ len enc dec al aux f allowed adm ht (sel Dset (topsB len dec x ℓ)) x ℓ g a

omit [DecidableEq D] [DecidableEq B] in
theorem aliasPts_length (n : Fin t → Sel E) (s : Fin t → B) :
    (aliasPts len al n s : List D).length ≤ t :=
  (List.length_filterMap_le _ _).trans (by simp)

omit [DecidableEq D] [DecidableEq B] in
theorem mem_aliasPts {n : Fin t → Sel E} {s : Fin t → B} {y : D} :
    y ∈ aliasPts len al n s ↔
      ∃ c, (n c).2 = len (n c).1 ∧ al.has (n c).1 = true ∧ al.enc (n c).1 (s c) = y := by
  unfold aliasPts
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨c, hc⟩
    by_cases h : (n c).2 = len (n c).1 ∧ al.has (n c).1 = true
    · simp only [h, and_self, ↓reduceIte, Option.some.injEq] at hc
      exact ⟨c, h.1, h.2, hc⟩
    · simp [h] at hc
  · rintro ⟨c, h1, h2, h3⟩
    exact ⟨c, by simp [h1, h2, h3]⟩

omit [DecidableEq D] in
/-- The deployed scheme with alias openings runs as the chain scheme. -/
theorem run_deployedA (H : D → Y) (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t)
    (τ : Requests (Sel E) B t) :
    run (deployedA (T := T) len enc dec al Dset aux f allowed adm ht) H k a τ =
      run (scheme len enc dec (oneShot aux f) allowed adm ht) H k a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query y next ih => simp only [run]; exact ih _ _
  | request i n next ih =>
    simp only [run]
    rw [ih]
    rfl

omit [DecidableEq D] in
/-- The deployed scheme with alias openings wins as `schemeA`. -/
theorem wins_deployedA (H : D → Y) (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t) :
    wins (deployedA (T := T) len enc dec al Dset aux f allowed adm ht) H k a =
      wins (schemeA len enc dec al (oneShot aux f) allowed adm ht) H k a := by
  simp only [wins, run_deployedA, run_schemeA]
  rfl

variable [Fintype D] [SampleableType Y]

/-- The alias openings only help the adversary: the advantage against `deployed` is at most
    the advantage against `deployedA`. So the bounds for `deployedA` imply the plain ones. -/
theorem advantage_deployed_le_deployedA (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    advantage (deployed (T := T) len enc dec Dset aux f allowed adm ht) adv ≤
      advantage (deployedA (T := T) len enc dec al Dset aux f allowed adm ht) adv := by
  have hk : ∀ H : D → Y, (deployedA (T := T) len enc dec al Dset aux f allowed adm ht).keygen H =
      (deployed (T := T) len enc dec Dset aux f allowed adm ht).keygen H := fun _ => rfl
  have hpk : ∀ k : (Fin E → B) × (Fin E → B),
      (deployedA (T := T) len enc dec al Dset aux f allowed adm ht).pk k =
        (deployed (T := T) len enc dec Dset aux f allowed adm ht).pk k := fun _ => rfl
  simp only [advantage, experiment, hk, hpk]
  refine prEvent_mono _ _ _ fun w hw => ?_
  have hw' : wins (scheme len enc dec (oneShot aux f) allowed adm ht) w.1 w.2.1 w.2.2 := by
    rw [← wins_deployed (T := T) len enc dec Dset aux f allowed adm ht]
    exact hw
  rw [wins_deployedA]
  exact wins_schemeA_of_wins len enc dec al (oneShot aux f) allowed adm ht hw'

/-- Without aliases the output has no alias point, so `AliasHidT` never holds. -/
theorem aliasHidT_none (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpJ len enc dec Dset)}[
      AliasHidT len enc dec (Alias.none enc dec) Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1
        w.2.2.2] = 0 := by
  refine prEvent_eq_zero_of_forall_not _ _ fun w h => ?_
  obtain ⟨n, s, τ, -, y, hy, -⟩ := h
  obtain ⟨c, -, h2, -⟩ := (mem_aliasPts len _).mp hy
  simp [Alias.none] at h2

/-- The game of Definition 4 against the deployed builder, alias openings allowed, is the
    ideal game of all candidates. -/
theorem advantage_deployedA_eq (hL : ∀ e, len e ≤ L)
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    advantage (deployedA (T := T) len enc dec al Dset aux f allowed adm ht) adv =
      Pr{let w ← bigGame (T := T) (L := L) aux f adv (inpDep len enc dec Dset)}[
        WinFullA len enc dec al Dset aux f allowed adm ht w.1 w.2.1 w.2.2.1 w.2.2.2] := by
  have hk : ∀ H : D → Y,
      (deployedA (T := T) len enc dec al Dset aux f allowed adm ht).keygen H =
      (do let x ← bigSecrets (T := T) aux f; return deployedKey len enc dec Dset H x) :=
    fun _ => rfl
  have hpk : ∀ k : (Fin E → B) × (Fin E → B),
      (deployedA (T := T) len enc dec al Dset aux f allowed adm ht).pk k = k.2 := fun _ => rfl
  simp only [advantage, experiment, bigGame, hk, hpk, prEvent_norm]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_congr' _ _ _ fun x => ?_
  exact Program.key (lenB len) (encB enc) (decB dec) (fun k => hL (ent k)) x
    (List.finRange _) (List.nodup_finRange _) (fun H =>
      (fun a => wins (deployedA (T := T) len enc dec al Dset aux f allowed adm ht) H
        (deployedKey len enc dec Dset H x) a) <$> adv (deployedKey len enc dec Dset H x).2)

end events

end Redraw

end Introspection.Malleable.Chain
