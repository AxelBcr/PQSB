import Introspection.Malleable.Chain.Fresh

/-! Hash chains with alias openings: definitions.

    The PQSB-legacy script accepts, for a list entry `e`, a second kind of opening:
    a value `Σ` with `SHA1(Σ) = C_e`, where `C_e` is the commitment of `e`
    (the scalar check of repetitions 1 to 3 can select a list commitment).
    `Chain.Valid` does not contain this pair. This file adds it as an alias opening.
    `Chain.Valid`, `Chain.scheme` and every theorem about them are unchanged: the plain
    theorems of Proposition 1 and of the builder that draws the secrets again are the case
    `Alias.none` (no entry has an alias) of the theorems with alias openings.

    * `Alias`: for each entry whether it has an alias (`has`), the point `enc e b`
      that the alias of `e` hashes for the value `b`, and how `dec e` reads the
      answer. An alias opening of `e` is the selection `(e, len e)`, the depth of the
      commitment, with a value `s` such that `dec e (H (enc e s)) = p e`.
    * `ValidA`, `schemeA`: `Valid` and `scheme` with the alias openings allowed in
      every component. Allowing them in every component only helps the adversary.
      Signing, the oracle and the keys are those of `scheme`, so the run, the queries
      and the decisive component of a run are those of `scheme` (`run_schemeA`).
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
    * `Alias.none`, `validA_none_iff`, `schemeA_none`, `aliasOK_none`: the trivial
      instance, at which `ValidA` is `Valid`, `schemeA` is `scheme` and `AliasOK` holds.

    The builder with secrets drawn again, for `schemeA` (`Redraw.deployedA`, `WinFullA`,
    `WinSelA`, `WinOneA`, `aliasPts`, `AliasHidT`, `aliasHidT_none`), is defined in
    `Chain/RedrawBasic.lean`.

    Files, in the order of the proof.
    * `AliasWins.lean`: `wins_impA`, a win is `AdvHit`, `VerHit`, `AliasVerHit` or
      `GuessHit`.
    * `AliasFresh.lean`: the verification of the decisive opening, alias included, reads at
      most `L` cells, and a redrawn cell is bad with probability at most `L·F/|Y|`.
    * `CommitRevealChainAlias.lean`: `verHitA_le`, `advantage_distinctA_le`,
      `advantage_distinctA_le_paper`, with the right sides of the plain theorems.
    * `AliasHidden.lean`, `AliasRestrict.lean`: the redraw machinery for the alias point
      (`aliasHidT_le`, `winSelA_of_winFullA`).
    * `CommitRevealChainRedraw.lean`, `CommitRevealChainRedrawCap.lean`:
      `advantage_redrawA_le`, `advantage_redrawA_le_paper`,
      `advantage_redraw_capA_le_paper`.
    * `PQSB/AliasLayout.lean`, `PQSB/AtRest.lean`: `legacyAlias`, `legacy_aliasOK`,
      `PQSB.legacy_at_rest_script`.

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

/-- No entry has an alias: the trivial instance, at which the alias theorems are the plain
    ones (`validA_none_iff`, `schemeA_none`, `aliasOK_none`). The maps are never read. -/
def Alias.none {B D Y : Type} {E : ℕ} (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B) :
    Alias E B D Y where
  has _ := false
  enc e := enc e 0
  dec e := dec e 0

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

/-- Without aliases, `ValidA` is `Valid`. -/
theorem validA_none_iff {H : D → Y} {p : Fin E → B} {n : Fin t → Sel E} {s : Fin t → B} :
    ValidA len enc dec (Alias.none enc dec) H p n s ↔ Valid len enc dec H p n s := by
  simp [ValidA, AliasOpen, Alias.none, Valid]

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

/-- Without aliases, `schemeA` is `scheme`. -/
theorem schemeA_none :
    schemeA len enc dec (Alias.none enc dec) secrets allowed adm ht =
      scheme len enc dec secrets allowed adm ht := by
  have hV : ∀ H p (n : Fin t → Sel E) s,
      ValidA len enc dec (Alias.none enc dec) H p n s ↔ Valid len enc dec H p n s :=
    fun _ _ _ _ => validA_none_iff len enc dec
  simp only [schemeA, scheme, hV]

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

/-- Without aliases, `AliasOK` holds. -/
theorem aliasOK_none : AliasOK len enc dec (Alias.none enc dec) :=
  ⟨fun _ h => by simp [Alias.none] at h, fun _ h => by simp [Alias.none] at h⟩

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

end Introspection.Malleable.Chain
