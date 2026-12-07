import Introspection.Malleable.CommitRevealChainRedrawCap

/-! Hash chains with alias openings: definitions.

    The PQSB-legacy script accepts, for a list entry `e`, a second kind of opening:
    a value `Σ` with `SHA1(Σ) = C_e`, where `C_e` is the commitment of `e`
    (the scalar check of repetitions 1 to 3 can select a list commitment).
    `Chain.Valid` does not contain this pair. This file adds it as an alias opening,
    on a separate path that leaves `Chain.Valid`, `Chain.scheme` and every theorem
    about them unchanged.

    * `Alias`: for each entry whether it has an alias (`has`), the point `enc e b`
      that the alias of `e` hashes for the value `b`, and how `dec e` reads the
      answer. An alias opening of `e` is the selection `(e, len e)`, the depth of the
      commitment, with a value `s` such that `dec e (H (enc e s)) = p e`.
    * `ValidA`, `schemeA`: `Valid` and `scheme` with the alias openings allowed in
      every component. Allowing them in every component only helps the adversary.
      Signing, the oracle and the keys are those of `scheme`, so the run, the queries
      and the decisive component of a run are those of `scheme`
      (`run_schemeA`, `experiment_schemeA`).
    * `AliasOK`: what the proof uses about the alias, for every entry `e` that has one. The
      alias reads an answer as the last link of `e` does (`dec_last`). A programmed chain
      point that equals the alias point of `e` is the first link of an entry `e'`, read
      as the alias reads it, and is not the point of the last link of `e` itself
      (`prog`). In PQSB-legacy the alias point is a SHA1 point, and the programmed SHA1
      points are the secrets of the scalar entries (`PQSB/AliasLayout.lean`).
    * `AliasVerHit`: the alias analogue of `VerHit`: the decisive opening is an alias
      opening, whose point the adversary did not query, that is not programmed, and
      whose fresh answer is read as the commitment.
    * `Fresh.decPA`, `Fresh.finVA`, `Fresh.decRobA`, `Fresh.badVA`: the robust
      decisive component, the verification program and the bad cells of
      `Chain/Fresh.lean`, for decisive components at depth `len e` too.
    * `Redraw.deployedA`, `WinFullA`, `WinSelA`, `WinOneA`, `aliasPts`, `AliasHidT`:
      the builder with secrets drawn again, for `schemeA`, and the event that the
      alias point of the output is a chain point of a candidate that is not
      selected (the alias analogue of `BadT`).

    Files, in the order of the proof.
    * `AliasWins.lean`: `wins_impA`, a win is `AdvHit`, `VerHit`, `AliasVerHit` or
      `GuessHit`.
    * `AliasFresh.lean`, `AliasFreshProb.lean`: the verification of the decisive opening,
      alias included, reads at most `L` cells, and a redrawn cell is bad with probability
      at most `L·F/|Y|`.
    * `CommitRevealChainAlias.lean`: `verHitA_le`, `advantage_distinctA_le`,
      `advantage_distinctA_le_paper`, with the right sides of the plain theorems.
    * `AliasHidden.lean`, `AliasRestrict.lean`: the redraw machinery for the alias point
      (`aliasHidT_le`, `winSelA_of_winFullA`).
    * `CommitRevealChainRedrawAlias.lean`: `advantage_redrawA_le`,
      `advantage_redrawA_le_paper`, `advantage_redraw_capA_le_paper`.
    * `PQSB/AliasLayout.lean`, `PQSB/AtRestScript.lean`: `legacyAlias`,
      `legacy_aliasOK`, `PQSB.legacy_at_rest_script`.

    Only the items of the script's reach that are 20 bytes long can be SHA1 digests: the
    list commitments `C_e` (this file), and the scalar commitments, whose openings are the
    regular ones. The dummy signatures `J_e` (9 bytes) and the floor (1 byte) cannot. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

/-- The alias of an entry, a second way to open its commitment: whether each entry has
    one (`has`), the point `enc e b` of the oracle that the alias of `e` hashes for
    the value `b`, and how it reads the answer (`dec e`). -/
structure Alias (E : ℕ) (B D Y : Type) where
  /-- The entries that have an alias. -/
  has : Fin E → Bool
  /-- The point that the alias of `e` hashes for the value `b`. -/
  enc : Fin E → B → D
  /-- How the alias of `e` reads the answer. -/
  dec : Fin E → Y → B

/-! ## The scheme with alias openings -/

section scheme
variable {B D Y : Type} {E t : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (al : Alias E B D Y)

/-- `s` is an alias opening of the selection `n`: `n` asks for the depth `len n.1` of
    the commitment, the entry has an alias, and the alias point of `s` is read as the
    commitment `p n.1`. -/
def AliasOpen (H : D → Y) (p : Fin E → B) (n : Sel E) (s : B) : Prop :=
  n.2 = len n.1 ∧ al.has n.1 = true ∧ al.dec n.1 (H (al.enc n.1 s)) = p n.1

/-- `Valid` with alias openings: every opening is a regular opening, below the chain
    length and walking forward to the commitment of its entry, or an alias opening. -/
def ValidA (H : D → Y) (p : Fin E → B) (n : Fin t → Sel E) (s : Fin t → B) : Prop :=
  ∀ i, ((n i).2 < len (n i).1 ∧
      walk enc dec H (n i).1 (n i).2 (len (n i).1 - (n i).2) (s i) = p (n i).1) ∨
    AliasOpen len al H p (n i) (s i)

instance [DecidableEq B] (H : D → Y) (p : Fin E → B) (n : Fin t → Sel E) (s : Fin t → B) :
    Decidable (ValidA len enc dec al H p n s) := by
  unfold ValidA AliasOpen; infer_instance

theorem valid_toA {H : D → Y} {p : Fin E → B} {n : Fin t → Sel E} {s : Fin t → B}
    (h : Valid len enc dec H p n s) : ValidA len enc dec al H p n s :=
  fun i => Or.inl (h i)

/-- `Chain.scheme` whose verification and variants also accept the alias openings. Keys,
    signing, the oracle and the allowed requests are those of `scheme`. -/
def schemeA [DecidableEq B] (secrets : ProbComp (Fin E → B))
    (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
    (adm : (Fin t → Sel E) → Bool) (ht : 0 < t) :
    Scheme D Y ((Fin E → B) × (Fin E → B)) (Fin E → B) (Sel E) B t :=
  { scheme len enc dec secrets allowed adm ht with
    verify := fun H p n s => adm n && decide (ValidA len enc dec al H p n s)
    mall := fun H p τ => {z | (adm z.1 && decide (ValidA len enc dec al H p z.1 z.2)) = true ∧
      ∀ i, Follows enc dec H τ (z.1 i) (z.2 i)}
    mall_mono := by
      intro H p τ τ' h z hz
      exact ⟨hz.1, fun i => (hz.2 i).mono enc dec h⟩
    mall_empty := by
      intro H p
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hall
      obtain ⟨j, d', r, hj, _, _⟩ := hall ⟨0, ht⟩
      simp [Requests.empty] at hj
    mall_self := by
      intro H k n hv
      exact ⟨hv, fun i => ⟨i, (n i).2, _, rfl, le_rfl, by simp⟩⟩ }

variable [DecidableEq B] (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The run against `schemeA` is the run against `scheme`. -/
theorem run_schemeA (H : D → Y) (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t)
    (τ : Requests (Sel E) B t) :
    run (schemeA len enc dec al secrets allowed adm ht) H k a τ =
      run (scheme len enc dec secrets allowed adm ht) H k a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query y next ih => simp only [run]; exact ih _ _
  | request i n next ih =>
    simp only [run]
    rw [ih]
    rfl

/-- The game against `schemeA` is the game against `scheme`: only the event differs. -/
theorem experiment_schemeA [Fintype D] [DecidableEq D] [SampleableType Y]
    (adv : Adversary D Y (Fin E → B) (Sel E) B t) :
    experiment (schemeA len enc dec al secrets allowed adm ht) adv =
      experiment (scheme len enc dec secrets allowed adm ht) adv := rfl

/-- A win against `scheme` is a win against `schemeA`: the alias openings only add valid
    pairs, and a variant of the requests is a variant under both. -/
theorem wins_schemeA_of_wins {H : D → Y} {k : (Fin E → B) × (Fin E → B)}
    {a : Tree D Y (Sel E) B t}
    (h : wins (scheme len enc dec secrets allowed adm ht) H k a) :
    wins (schemeA len enc dec al secrets allowed adm ht) H k a := by
  obtain ⟨n, s, τ, hrun, hver, hmall⟩ := h
  refine ⟨n, s, τ, (run_schemeA len enc dec al secrets allowed adm ht H k a _).trans hrun,
    ?_, fun hm => hmall ?_⟩
  · change (adm n && decide (ValidA len enc dec al H k.2 n s)) = true
    have h1 : (adm n && decide (Valid len enc dec H k.2 n s)) = true := hver
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    exact ⟨h1.1, valid_toA len enc dec al h1.2⟩
  · exact ⟨hver, hm.2⟩

end scheme

/-! ## The events of the proof -/

section ideal
variable {B D Y : Type} {E t L : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (al : Alias E B D Y)

/-- What the proof uses about the alias, for every entry `e` that has one.
    * `dec_last`: the alias reads an answer as the last link of `e` does, so an alias
      answer that is read as the commitment is an answer that a link of `e` reads as
      its next chain value (`Lands`).
    * `prog`: a programmed chain point that is the alias point of `e` is the first link
      (`k = 0`) of an entry `e'`, read as the alias reads it, and it is not the point of
      the last link of `e` itself. Then the table answers it with a link of `e'`, which
      the alias reads as the chain value `k + 1` of `e'`, and that is not the commitment
      of `e` by `Distinct`. (The first link is the point of a secret, which is what the
      redraw proof needs to bound `AliasHidT`.) -/
structure AliasOK : Prop where
  dec_last : ∀ e, al.has e = true → al.dec e = dec e (len e - 1)
  prog : ∀ e, al.has e = true → ∀ b e' k b', k < len e' → al.enc e b = enc e' k b' →
    k = 0 ∧ dec e' k = al.dec e ∧ ¬ (e' = e ∧ k + 1 = len e)

variable [DecidableEq B] [DecidableEq D] (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- Verification of the decisive opening, an alias opening, evaluates its alias point at
    a point that the adversary did not query and that is not programmed, and the
    fresh answer is read as the commitment of its entry. -/
def AliasVerHit (x : Fin E → B) (ℓ : Fin E → Fin L → Y) (g : D → Y)
    (a : Tree D Y (Sel E) B t) : Prop :=
  ∃ e s, decSel len enc dec secrets allowed adm ht x ℓ g a = some ((e, len e), s) ∧
    al.has e = true ∧ al.enc e s ∉ advQueries len enc dec secrets allowed adm ht x ℓ g a ∧
    ¬ Programmed len enc dec x ℓ (al.enc e s) ∧
    al.dec e (g (al.enc e s)) = chainVal dec x ℓ e (len e)

end ideal

/-! ## The robust decisive component and the verification program -/

namespace Fresh

section decisive
variable {B D Y : Type} {E t L : ℕ} [DecidableEq D] (len : Fin E → ℕ)
  (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) (al : Alias E B D Y)
  (x : Fin E → B) (ℓ : Fin E → Fin L → Y)

/-- The selection `n` can be in a valid output: below its chain length, or at it for an
    entry with an alias. -/
def OkDepth (n : Sel E) : Prop := n.2 < len n.1 ∨ (n.2 = len n.1 ∧ al.has n.1 = true)

omit [DecidableEq D] in
theorem OkDepth.le_len {n : Sel E} (h : OkDepth len al n) : n.2 ≤ len n.1 := by
  rcases h with h | ⟨h, _⟩ <;> omega

open Classical in
/-- The first component of an admissible depth whose opening does not follow from the
    replies, with the chain value in place of the walk of the table: `decP` with the
    alias openings. -/
noncomputable def decPA (n : Fin t → Sel E) (s : Fin t → B) (τ : Requests (Sel E) B t) :
    Option (Fin t) :=
  (List.finRange t).find? fun i =>
    decide (OkDepth len al (n i)) && !decide (FollowsC dec x ℓ τ (n i) (s i))

/-- The program that follows the replay by verifying the decisive opening: the walk of a
    regular opening, one read at the alias point of an alias opening. -/
noncomputable def finVA (n : Fin t → Sel E) (s : Fin t → B) (τ : Requests (Sel E) B t) :
    OracleComp (CommitReveal.Spec D Y) Unit :=
  match decPA len dec al x ℓ n s τ with
  | some i =>
    if (n i).2 < len (n i).1 then
      verify len enc dec x ℓ (n i).1 (len (n i).1 - (n i).2) (n i).2 (s i)
    else step len enc dec x ℓ (al.enc (n i).1 (s i)) fun _ => pure ()
  | none => pure ()

variable [DecidableEq B] (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (secrets : ProbComp (Fin E → B)) (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The robust decisive selection and opening, alias openings included. -/
noncomputable def decRobA (g : D → Y) (a : Tree D Y (Sel E) B t) : Option (Sel E × B) :=
  match outcome len enc dec secrets allowed adm ht x ℓ g a with
  | some (n, s, τ) => (decPA len dec al x ℓ n s τ).map fun i => (n i, s i)
  | none => none

/-- The cell `y` is bad: it is not queried by the run, not programmed, and its answer is
    read through a link of the decisive chain as the next chain value. -/
abbrev badVA (a : Tree D Y (Sel E) B t) (y : D) (g : D → Y) : Prop :=
  y ∉ advQueries len enc dec secrets allowed adm ht x ℓ g a ∧ ¬ Programmed len enc dec x ℓ y ∧
    ∃ e d s k, decRobA len enc dec al x ℓ allowed secrets adm ht g a = some ((e, d), s) ∧
      k < len e ∧ dec e k (g y) = chainVal dec x ℓ e (k + 1)

end decisive

end Fresh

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
