import Introspection.Malleable.Chain.DerivePrfLazyTree

/-! A lazily sampling distinguisher for the PRF step, step 2: the win check as an oracle
    algorithm (`runTree`, `winTree`, `run_runTree`, `winTree_run`, `winTree_within`).
    Used by `DerivePrfLazy.lean`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Derive

/-! ## The win check as an oracle algorithm -/

section win
variable {B D Y : Type} {E t : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B) (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)

/-- The run of the adversary tree `a` against the chain scheme on the secrets `x`, from the
    answered requests `τ` (`run` of `Malleable/Basic.lean`): a hash query of the tree is a query,
    and the signature of a request is the walk of its secret. -/
def runTree (x : Fin E → B) :
    Tree D Y (Sel E) B t → Requests (Sel E) B t →
      OTree D Y (Option ((Fin t → Sel E) × (Fin t → B) × Requests (Sel E) B t))
  | .done n s, τ => .done (some (n, s, τ))
  | .query y next, τ => .query y fun v => runTree x (next v) τ
  | .request i n next, τ =>
    if (τ i).isNone && allowed τ.asked i n then
      (walkTree enc dec n.1 0 (min n.2 (len n.1)) (x n.1)).bind fun s =>
        runTree x (next s) (Function.update τ i (some (n, s)))
    else .done none

/-- The number of components that have no answered request yet. -/
def openSlots {N S : Type} (τ : Requests N S t) : ℕ :=
  (Finset.univ.filter fun i => (τ i).isNone).card

theorem openSlots_empty {N S : Type} : openSlots (Requests.empty : Requests N S t) = t := by
  simp [openSlots, Requests.empty]

theorem openSlots_pos {N S : Type} {τ : Requests N S t} {i : Fin t} (h : (τ i).isNone = true) :
    0 < openSlots τ :=
  Finset.card_pos.mpr ⟨i, by simpa using h⟩

/-- An answered request closes one component. -/
theorem openSlots_update {N S : Type} {τ : Requests N S t} {i : Fin t}
    (h : (τ i).isNone = true) (v : N × S) :
    openSlots (Function.update τ i (some v)) + 1 = openSlots τ := by
  unfold openSlots
  have hs : (Finset.univ.filter fun j => (Function.update τ i (some v) j).isNone) =
      (Finset.univ.filter fun j => (τ j).isNone).erase i := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [hs]
  exact Finset.card_erase_add_one (by simpa using h)

/-- If the tree `a` makes at most `Q` hash queries and at most `r` components have no answered
    request yet (`openSlots τ ≤ r`), `runTree` from the requests `τ` queries at most
    `Q + r·L` points: `Q` for the tree, and at most `L` (a walk of at most `L` links) for the
    signature of each of the at most `r` requests that it can still answer. -/
theorem runTree_within {L : ℕ} (hL : ∀ e, len e ≤ L) (x : Fin E → B)
    (a : Tree D Y (Sel E) B t) :
    ∀ (Q : ℕ), a.Within Q → ∀ (τ : Requests (Sel E) B t) (r : ℕ), openSlots τ ≤ r →
      (runTree len enc dec allowed x a τ).Within (Q + r * L) := by
  induction a with
  | done n s => exact fun _ _ _ _ _ => .done _ _
  | query y next ih =>
    intro Q hq τ r hr
    cases hq with
    | query _ _ q hq =>
      rw [show q + 1 + r * L = q + r * L + 1 by omega]
      exact .query _ _ _ fun v => ih v q (hq v) τ r hr
  | request i n next ih =>
    intro Q hq τ r hr
    cases hq with
    | request _ _ _ _ hq =>
      simp only [runTree]
      split_ifs with hc
      · have hτ : (τ i).isNone = true := (Bool.and_eq_true_iff.mp hc).1
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := openSlots_pos hτ; omega⟩
        have hw := (walkTree_within enc dec n.1 (min n.2 (len n.1)) 0 (x n.1)).mono
          ((min_le_right _ _).trans (hL n.1))
        refine (hw.bind fun s => ih s Q (hq s) _ r' ?_).mono (le_of_eq ?_)
        · have := openSlots_update hτ (n, s)
          omega
        · ring
      · exact .done _ _

/-- The walks of the verification: every opening `s i` is walked forward from its depth
    `(n i).2`, and its end compared with the commitment of its entry. -/
def walksTree (p : Fin E → B) (n : Fin t → Sel E) (s : Fin t → B) : OTree D Y Prop :=
  OTree.all t fun i =>
    (walkTree enc dec (n i).1 (n i).2 (len (n i).1 - (n i).2) (s i)).bind fun v =>
      .done (v = p (n i).1)

/-- Against the table `H`, `walksTree` checks that every opening walks to the commitment of its
    entry (the second part of `Valid`). -/
theorem run_walksTree (H : D → Y) (p : Fin E → B) (n : Fin t → Sel E) (s : Fin t → B) :
    (walksTree len enc dec p n s).run H =
      ∀ i, walk enc dec H (n i).1 (n i).2 (len (n i).1 - (n i).2) (s i) = p (n i).1 := by
  simp [walksTree, OTree.run_all, OTree.run_bind, run_walkTree, OTree.run]

/-- `walksTree` queries at most `t·L` points when every chain has at most `L` links. -/
theorem walksTree_within {L : ℕ} (hL : ∀ e, len e ≤ L) (p : Fin E → B) (n : Fin t → Sel E)
    (s : Fin t → B) : (walksTree len enc dec p n s : OTree D Y Prop).Within (t * L) :=
  OTree.all_within fun i => by
    have h := (walkTree_within enc dec (n i).1 (len (n i).1 - (n i).2) (n i).2 (s i)).bind
      (k := fun v => (OTree.done (v = p (n i).1) : OTree D Y Prop)) (r := 0) fun _ => .done _ 0
    exact h.mono (by have := hL (n i).1; omega)

/-- Whether the opening `y` of the selection `n` follows from the answered requests `τ`
    (`Follows`): the requests for the same entry at a depth `d ≤ n.2` are walked forward. -/
def followsTree (τ : Requests (Sel E) B t) (n : Sel E) (y : B) : OTree D Y Prop :=
  OTree.any t fun j =>
    match τ j with
    | none => .done False
    | some ((e, d), r) =>
      if e = n.1 ∧ d ≤ n.2 then
        (walkTree enc dec e d (n.2 - d) r).bind fun v => .done (v = y)
      else .done False

/-- Against the table `H`, `followsTree` decides `Follows`. -/
theorem run_followsTree (H : D → Y) (τ : Requests (Sel E) B t) (n : Sel E) (y : B) :
    (followsTree enc dec τ n y).run H ↔ Follows enc dec H τ n y := by
  rw [followsTree, OTree.run_any]
  unfold Follows
  refine exists_congr fun j => ?_
  rcases hτ : τ j with _ | ⟨⟨e, d⟩, r⟩
  · simp [OTree.run]
  · by_cases hc : e = n.1 ∧ d ≤ n.2
    · obtain ⟨rfl, hd⟩ := hc
      simp [hd, OTree.run_bind, run_walkTree, OTree.run]
    · simp only [hc, ite_false, OTree.run, false_iff]
      rintro ⟨d', r', h, hd, -⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨he, rfl⟩, -⟩ := h
      exact hc ⟨he, hd⟩

/-- `followsTree` queries at most `t·L` points when the depth of the selection is at most `L`. -/
theorem followsTree_within {L : ℕ} (τ : Requests (Sel E) B t) (n : Sel E) (y : B)
    (hn : n.2 ≤ L) : (followsTree enc dec τ n y : OTree D Y Prop).Within (t * L) :=
  OTree.any_within fun j => by
    rcases τ j with _ | ⟨⟨e, d⟩, r⟩
    · exact .done _ _
    · dsimp only
      split_ifs
      · exact ((walkTree_within enc dec e (n.2 - d) d r).bind
          (k := fun v => (OTree.done (v = y) : OTree D Y Prop)) (r := 0) fun _ => .done _ 0).mono
          (by omega)
      · exact .done _ _

/-- The win check of the chain scheme on the key `k = (secrets, commitments)` as an oracle
    algorithm: run the tree `a` (`runTree`); if it ends with the openings `s` of the selections
    `n` and the answered requests `τ`, check that the selections pass `adm` and their depths
    are below the chain lengths, walk the openings to the commitments (`walksTree`), and
    check that some opening does not follow from `τ` (`followsTree`). -/
def winTree (adm : (Fin t → Sel E) → Bool) (k : (Fin E → B) × (Fin E → B))
    (a : Tree D Y (Sel E) B t) : OTree D Y Prop :=
  (runTree len enc dec allowed k.1 a Requests.empty).bind fun
    | none => .done False
    | some (n, s, τ) =>
      if adm n = true ∧ ∀ i, (n i).2 < len (n i).1 then
        (walksTree len enc dec k.2 n s).bind fun w =>
          (OTree.all t fun i => followsTree enc dec τ (n i) (s i)).bind fun f =>
            .done (w ∧ ¬ f)
      else .done False

/-- If the tree `a` makes at most `Q` hash queries and every chain has at most `L` links, the
    win check queries at most `Q + t·L + (t·L + t·(t·L))` points: the tree and the signatures
    of at most `t` requests (`Q + t·L`), the `t` walks of the verification (`t·L`), and for each
    of the `t` selections the walks of the at most `t` requests (`t·(t·L)`; they are made only
    when the depths are below the chain lengths, so below `L`). -/
theorem winTree_within {L Q : ℕ} (hL : ∀ e, len e ≤ L) (adm : (Fin t → Sel E) → Bool)
    (k : (Fin E → B) × (Fin E → B)) {a : Tree D Y (Sel E) B t} (ha : a.Within Q) :
    (winTree len enc dec allowed adm k a : OTree D Y Prop).Within
      (Q + t * L + (t * L + t * (t * L))) := by
  refine (runTree_within len enc dec allowed hL k.1 a Q ha Requests.empty t
    openSlots_empty.le).bind ?_
  rintro (_ | ⟨n, s, τ⟩)
  · exact .done _ _
  · dsimp only
    split_ifs with hc
    · refine (walksTree_within len enc dec hL k.2 n s).bind fun w => ?_
      have h2 : ∀ i, (followsTree enc dec τ (n i) (s i) : OTree D Y Prop).Within (t * L) :=
        fun i => followsTree_within enc dec τ (n i) (s i)
          (by have := hc.2 i; have := hL (n i).1; omega)
      exact ((OTree.all_within h2).bind fun f => OTree.Within.done (w ∧ ¬ f) 0).mono
        (le_of_eq (by ring))
    · exact .done _ _

section scheme
variable [DecidableEq B] (secrets : ProbComp (Fin E → B)) (adm : (Fin t → Sel E) → Bool)
  (ht : 0 < t)

theorem scheme_allowed :
    (Chain.scheme len enc dec secrets allowed adm ht).allowed = allowed := rfl

theorem scheme_pk (k : (Fin E → B) × (Fin E → B)) :
    (Chain.scheme len enc dec secrets allowed adm ht).pk k = k.2 := rfl

theorem scheme_sign (H : D → Y) (k : (Fin E → B) × (Fin E → B)) (i : Fin t) (n : Sel E) :
    (Chain.scheme len enc dec secrets allowed adm ht).sign H k i n =
      walk enc dec H n.1 0 (min n.2 (len n.1)) (k.1 n.1) := rfl

theorem scheme_verify (H : D → Y) (p : Fin E → B) (n : Fin t → Sel E) (s : Fin t → B) :
    (Chain.scheme len enc dec secrets allowed adm ht).verify H p n s =
      (adm n && decide (Valid len enc dec H p n s)) := rfl

theorem mem_scheme_mall (H : D → Y) (p : Fin E → B) (τ : Requests (Sel E) B t)
    (z : (Fin t → Sel E) × (Fin t → B)) :
    z ∈ (Chain.scheme len enc dec secrets allowed adm ht).mall H p τ ↔
      (adm z.1 && decide (Valid len enc dec H p z.1 z.2)) = true ∧
        ∀ i, Follows enc dec H τ (z.1 i) (z.2 i) := Iff.rfl

/-- `runTree` is `run` of the chain scheme on the key `(x, p)`. -/
theorem run_runTree (H : D → Y) (x p : Fin E → B) (a : Tree D Y (Sel E) B t) :
    ∀ τ : Requests (Sel E) B t, (runTree len enc dec allowed x a τ).run H =
      run (Chain.scheme len enc dec secrets allowed adm ht) H (x, p) a τ := by
  induction a with
  | done n s => intro τ; rfl
  | query y next ih =>
    intro τ
    simp only [runTree, OTree.run, run]
    exact ih (H y) τ
  | request i n next ih =>
    intro τ
    simp only [runTree, run, scheme_allowed, scheme_sign]
    by_cases hc : ((τ i).isNone && allowed τ.asked i n) = true
    · simp only [hc, ↓reduceIte, OTree.run_bind, run_walkTree]
      exact ih _ _
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, OTree.run]

/-- The win check, run, is `wins` of the chain scheme on the key `k`, for every distribution of
    the secrets. -/
theorem winTree_run (H : D → Y) (k : (Fin E → B) × (Fin E → B)) (a : Tree D Y (Sel E) B t) :
    (winTree len enc dec allowed adm k a).run H ↔
      wins (Chain.scheme len enc dec secrets allowed adm ht) H k a := by
  obtain ⟨x, p⟩ := k
  rw [winTree, OTree.run_bind, run_runTree len enc dec allowed secrets adm ht H x p]
  unfold wins
  rcases hr : run (Chain.scheme len enc dec secrets allowed adm ht) H (x, p) a Requests.empty with
    _ | ⟨n, s, τ⟩
  · simp [OTree.run]
  · constructor
    · intro h
      dsimp only at h
      by_cases hc : adm n = true ∧ ∀ i, (n i).2 < len (n i).1
      · rw [ite_eq_left hc] at h
        simp only [OTree.run_bind, run_walksTree, OTree.run_all, run_followsTree, OTree.run] at h
        refine ⟨n, s, τ, rfl, ?_, fun hm => h.2 ((mem_scheme_mall len enc dec allowed secrets adm
          ht H p τ (n, s)).mp hm).2⟩
        simp only [scheme_pk, scheme_verify, Bool.and_eq_true, decide_eq_true_eq, Valid]
        exact ⟨hc.1, fun i => ⟨hc.2 i, h.1 i⟩⟩
      · rw [ite_eq_right hc] at h
        exact h.elim
    · rintro ⟨n', s', τ', h, hv, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [scheme_pk, scheme_verify, Bool.and_eq_true, decide_eq_true_eq, Valid] at hv
      have hc : adm n = true ∧ ∀ i, (n i).2 < len (n i).1 := ⟨hv.1, fun i => (hv.2 i).1⟩
      dsimp only
      rw [ite_eq_left hc]
      simp only [OTree.run_bind, run_walksTree, OTree.run_all, run_followsTree, OTree.run]
      refine ⟨fun i => (hv.2 i).2, fun hf => hm ?_⟩
      refine (mem_scheme_mall len enc dec allowed secrets adm ht H p τ (n, s)).mpr ⟨?_, hf⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, Valid]
      exact hv

end scheme

end win

end Derive
end Introspection.Malleable.Chain
