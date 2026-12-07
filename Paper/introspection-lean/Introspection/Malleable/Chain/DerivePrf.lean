import Introspection.Malleable.Chain.DeriveBasic

/-! Seed derivation through a pseudorandom function (PRF), for keys of any type
    (`Chain/DeriveBasic.lean`): the values of the items are `F s j` for a keyed function
    `F : S → J → Y` and a root `s ← root`, and the oracle `H : D → Y` is read only by the
    derivation `K` (in the instances, by the commitments: the hash functions stay a random
    oracle).

    PRF game. A distinguisher (`PrfDist`) draws an algorithm with oracle access to a function
    `X → Y` (`OTree`: adaptive queries, then a randomized verdict; its coins are drawn before
    and after the queries, so it is an oracle algorithm of the usual kind, and a PRF assumption
    on `F` bounds its advantage). In the real world (`prfReal`) the oracle is `F s` for a
    uniform key `s`; in the ideal world (`prfIdeal`) it is a uniform function.
    `prfAdvantage F D = |Pr[real] - Pr[ideal]|`.

    The distinguisher of an adversary (`prfDist`, `D_A`). It queries every item `j : J`
    (`queryAll`, `Fintype.card J` queries, `prfDist_within`), then (`verdict`) draws the oracle
    `H` itself, derives the key `K f H` from the answers `f`, runs the adversary on the
    commitments and the leak of the key, and accepts when the adversary wins with a key in `P`.

    * `game_prfGen`, `game_uniform`, `game_idealGen`: the game against `prfGen root F K` is
      `verdict` after the root; for a uniform root it is the real world of `D_A`; the game
      against `idealGen K` (uniform item values) is the ideal world of `D_A`.
    * `prf_le`: a win with a key in `P` against `prfGen root F K` has at most the probability of
      a win with a key in `P` against `idealGen K`, plus `prfAdvantage F D_A`, plus `rootDist
      root`, the statistical distance of the root from a uniform root (`prEvent_root_le`;
      `rootDist_uniform`, `rootDist_unitDraw`: it is `0` for a uniform root and for the answer
      at one point of the oracle; `rootDist_ge`: it is at least `Pr[root ∈ T] - |T|/|S|` for
      every set `T` of roots).
    * `keyEvent_prf_le`: the same for an event `R` of the key alone, with the distinguisher
      `keyDist K R` (`D_R`: it queries every item, draws the oracle and accepts when the key is
      in `R`; `keyDist_within`).

    Not covered here: that the root is uniform (`rootDist`, a term of the bound, not an
    assumption). `D_A` draws the oracle `H` as a whole table; `Chain/DerivePrfLazy.lean` gives a
    lazily sampling version with the same advantage and counts its queries, and
    `Chain/DerivePrfStd.lean` relates this PRF game to VCVio's (`prfAdvantage_eq_std`). -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Derive
open Fav

/-! ## Oracle algorithms and the PRF game -/

/-- An algorithm with oracle access to a function `X → Y`: adaptive queries, then a result. -/
inductive OTree (X Y α : Type) where
  | done (a : α)
  | query (x : X) (next : Y → OTree X Y α)

section prf
variable {S X Y α : Type}

/-- Run the algorithm against the function `f`. -/
def OTree.run (f : X → Y) : OTree X Y α → α
  | .done a => a
  | .query x next => (next (f x)).run f

/-- At most `q` queries on every path. -/
inductive OTree.Within : OTree X Y α → ℕ → Prop where
  | done (a : α) (q : ℕ) : Within (.done a) q
  | query (x : X) (next : Y → OTree X Y α) (q : ℕ) :
      (∀ y, Within (next y) q) → Within (.query x next) (q + 1)

/-- A PRF distinguisher: it draws an algorithm with oracle access to a function `X → Y`, whose
    result is a randomized verdict. -/
abbrev PrfDist (X Y : Type) := ProbComp (OTree X Y (ProbComp Prop))

/-- The real world: a uniform key `s`, the oracle `F s`. -/
noncomputable def prfReal [SampleableType S] (F : S → X → Y) (D : PrfDist X Y) :
    ProbComp Prop := do
  let s ← $ᵗ S
  let T ← D
  T.run (F s)

/-- The ideal world: a uniform function. -/
noncomputable def prfIdeal [Fintype X] [SampleableType Y] (D : PrfDist X Y) : ProbComp Prop := do
  let f ← draw X Y
  let T ← D
  T.run f

/-- `Adv_PRF(D) = |Pr[D accepts in the real world] - Pr[D accepts in the ideal world]|`
    (`ENNReal.absDiff`, the distance that VCVio's `PRFScheme.prfAdvantage` uses). -/
noncomputable def prfAdvantage [SampleableType S] [Fintype X] [SampleableType Y]
    (F : S → X → Y) (D : PrfDist X Y) : ℝ≥0∞ :=
  ENNReal.absDiff (prEvent (prfReal F D)) (prEvent (prfIdeal D))

theorem prfReal_le [SampleableType S] [Fintype X] [SampleableType Y] (F : S → X → Y)
    (D : PrfDist X Y) : prEvent (prfReal F D) ≤ prEvent (prfIdeal D) + prfAdvantage F D :=
  le_add_tsub.trans (add_le_add le_rfl le_self_add)

/-- `δ_root`: the statistical distance of the root from a uniform root, the sum over the roots
    `s` of `max 0 (Pr[root = s] - 1/|S|)`. -/
noncomputable def rootDist [Fintype S] (root : ProbComp S) : ℝ≥0∞ :=
  ∑ s, (Pr{let r ← root}[r = s] - (Fintype.card S : ℝ≥0∞)⁻¹)

theorem rootDist_uniform [Fintype S] [SampleableType S] : rootDist ($ᵗ S) = 0 := by
  simp [rootDist, SampleableType.prEvent_uniformSample_eq_singleton]

/-- The answer at one point of a uniform oracle is a uniform root. -/
theorem rootDist_unitDraw [Fintype S] [SampleableType S] :
    rootDist (unitDraw : ProbComp S) = 0 := by
  simp [rootDist, prEvent_unitDraw]

/-- A root that falls in a set `T` of roots with probability `p` is at distance at least
    `p - |T|/|S|` from a uniform root: a root that takes few values is far from uniform. -/
theorem rootDist_ge [Fintype S] [DecidableEq S] (root : ProbComp S) (T : Finset S) :
    Pr{let r ← root}[r ∈ T] - T.card * (Fintype.card S : ℝ≥0∞)⁻¹ ≤ rootDist root := by
  have h := prEvent_bind_eq_sum_fintype root pure (· ∈ T)
  simp only [bind_pure, prEvent_pure, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
    Finset.univ_inter] at h
  rw [h, rootDist]
  calc _ = ∑ s ∈ T, Pr{let r ← root}[r = s] - ∑ s ∈ T, (Fintype.card S : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ T, (Pr{let r ← root}[r = s] - (Fintype.card S : ℝ≥0∞)⁻¹) := by
        refine tsub_le_iff_right.mpr ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun s _ => le_tsub_add
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ T)

/-- An event after a root is at most the event after a uniform root plus `rootDist`. -/
theorem prEvent_root_le [Fintype S] [SampleableType S] (root : ProbComp S)
    (g : S → ProbComp Prop) : prEvent (root >>= g) ≤ prEvent ($ᵗ S >>= g) + rootDist root := by
  have h := prEvent_bind_eq_sum_fintype root g id
  have hu := prEvent_bind_eq_sum_fintype ($ᵗ S) g id
  simp only [id_map] at h hu
  have hq : ∀ s, prEvent ((fun x => x = s) <$> ($ᵗ S)) = (Fintype.card S : ℝ≥0∞)⁻¹ :=
    SampleableType.prEvent_uniformSample_eq_singleton
  rw [h, hu, rootDist, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [hq]
  calc _ ≤ ((Fintype.card S : ℝ≥0∞)⁻¹ + (prEvent ((fun x => x = s) <$> root) -
          (Fintype.card S : ℝ≥0∞)⁻¹)) * prEvent (g s) := by gcongr; exact le_add_tsub
    _ = (Fintype.card S : ℝ≥0∞)⁻¹ * prEvent (g s) + (prEvent ((fun x => x = s) <$> root) -
          (Fintype.card S : ℝ≥0∞)⁻¹) * prEvent (g s) := add_mul _ _ _
    _ ≤ _ := by gcongr; exact mul_le_of_le_one_right zero_le (prEvent_le_one _)

/-! ## Querying every point -/

section query
variable [DecidableEq X]

/-- Query the points of `l` in order, writing each answer into the table `g`; then `k` of the
    table. -/
def queryList (k : (X → Y) → α) : List X → (X → Y) → OTree X Y α
  | [], g => .done (k g)
  | x :: l, g => .query x fun y => queryList k l (Function.update g x y)

theorem run_queryList (k : (X → Y) → α) (f : X → Y) (l : List X) (g : X → Y) :
    (queryList k l g).run f = k (fun y => if y ∈ l then f y else g y) := by
  induction l generalizing g with
  | nil => simp [queryList, OTree.run]
  | cons x l ih =>
    simp only [queryList, OTree.run, ih]
    congr 1
    funext y
    by_cases hy : y ∈ l
    · simp [hy]
    · by_cases hx : y = x
      · subst hx; simp [hy]
      · simp [hy, hx]

theorem queryList_within (k : (X → Y) → α) (l : List X) (g : X → Y) :
    (queryList k l g).Within l.length := by
  induction l generalizing g with
  | nil => exact .done _ _
  | cons x l ih => exact .query _ _ _ fun y => ih _

variable [Fintype X] [Inhabited Y]

/-- Query every point of `X`, then `k` of the answers. -/
noncomputable def queryAll (k : (X → Y) → α) : OTree X Y α :=
  queryList k Finset.univ.toList default

theorem run_queryAll (k : (X → Y) → α) (f : X → Y) : (queryAll k).run f = k f := by
  rw [queryAll, run_queryList]
  congr 1
  funext y
  simp

theorem queryAll_within (k : (X → Y) → α) : (queryAll k).Within (Fintype.card X) := by
  have h := queryList_within k Finset.univ.toList default
  rwa [Finset.length_toList, Finset.card_univ] at h

end query

end prf

/-! ## The game with the item values of a keyed function -/

section game
variable {S J Kt Λ B D Y : Type} {E t : ℕ} [Fintype D] [Fintype J]
  [DecidableEq J] [SampleableType Y] [Inhabited Y] [DecidableEq B]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (secrets : ProbComp (Fin E → B))
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- Key generation through a keyed function: a root `s ← root`, the item values `F s`. -/
def prfGen (root : ProbComp S) (F : S → J → Y) (K : (J → Y) → (D → Y) → Kt) (H : D → Y) :
    ProbComp Kt := do
  let s ← root
  return K (F s) H

/-- What `D_A` does with the answers `f` of its queries: it draws the oracle `H`, derives the key
    `K f H`, runs the adversary on the commitments and the leak of the key, and accepts when
    the adversary wins with a key in `P`. -/
noncomputable def verdict (K : (J → Y) → (D → Y) → Kt) (core : Kt → (Fin E → B) × (Fin E → B))
    (leak : Kt → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop)
    (f : J → Y) : ProbComp Prop := do
  let H ← $ᵗ (D → Y)
  let a ← adv ((core (K f H)).2, leak (K f H))
  return wins (Chain.scheme len enc dec secrets allowed adm ht) H (core (K f H)) a ∧ P (K f H)

/-- The distinguisher `D_A` of the adversary: it queries every item, then `verdict`. -/
noncomputable def prfDist (K : (J → Y) → (D → Y) → Kt) (core : Kt → (Fin E → B) × (Fin E → B))
    (leak : Kt → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop) :
    ProbComp (OTree J Y (ProbComp Prop)) :=
  pure (queryAll (verdict len enc dec secrets allowed adm ht K core leak adv P))

/-- `D_A` makes one query per item. -/
theorem prfDist_within (K : (J → Y) → (D → Y) → Kt) (core : Kt → (Fin E → B) × (Fin E → B))
    (leak : Kt → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop) :
    ∀ T ∈ support (prfDist len enc dec secrets allowed adm ht K core leak adv P),
      T.Within (Fintype.card J) := by
  intro T hT
  simp only [prfDist, support_pure, Set.mem_singleton_iff] at hT
  exact hT ▸ queryAll_within _

omit [Fintype J] [DecidableEq J] [Inhabited Y] in
/-- The game against `prfGen root F K` draws the root, then runs `verdict` on `F s`. -/
theorem game_prfGen (root : ProbComp S) (F : S → J → Y) (K : (J → Y) → (D → Y) → Kt)
    (core : Kt → (Fin E → B) × (Fin E → B)) (leak : Kt → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop) :
    Pr{let w ← experimentLeak
        (coreScheme len enc dec secrets allowed adm ht core (prfGen root F K)) leak adv}[
      wins (coreScheme len enc dec secrets allowed adm ht core (prfGen root F K))
        w.1 w.2.1 w.2.2 ∧ P w.2.1] =
      prEvent (root >>= fun s => verdict len enc dec secrets allowed adm ht K core leak adv P
        (F s)) := by
  simp only [experimentLeak, prfGen, verdict, coreScheme_keygen, coreScheme_pk, prEvent_norm,
    wins_coreScheme len enc dec secrets allowed adm ht core (prfGen root F K) secrets]
  rw [prEvent_bind_bind_swap]

/-- With a uniform root, the game against `prfGen` is the real world of `D_A`. -/
theorem game_uniform [SampleableType S] (F : S → J → Y) (K : (J → Y) → (D → Y) → Kt)
    (core : Kt → (Fin E → B) × (Fin E → B)) (leak : Kt → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop) :
    Pr{let w ← experimentLeak
        (coreScheme len enc dec secrets allowed adm ht core (prfGen ($ᵗ S) F K)) leak adv}[
      wins (coreScheme len enc dec secrets allowed adm ht core (prfGen ($ᵗ S) F K))
        w.1 w.2.1 w.2.2 ∧ P w.2.1] =
      prEvent (prfReal F (prfDist len enc dec secrets allowed adm ht K core leak adv P)) := by
  rw [game_prfGen]
  simp only [prfReal, prfDist, pure_bind, run_queryAll]

/-- The game against `idealGen K` (uniform item values) is the ideal world of `D_A`. -/
theorem game_idealGen (K : (J → Y) → (D → Y) → Kt) (core : Kt → (Fin E → B) × (Fin E → B))
    (leak : Kt → Λ) (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop) :
    Pr{let w ← experimentLeak
        (coreScheme len enc dec secrets allowed adm ht core (idealGen K)) leak adv}[
      wins (coreScheme len enc dec secrets allowed adm ht core (idealGen K))
        w.1 w.2.1 w.2.2 ∧ P w.2.1] =
      prEvent (prfIdeal (prfDist len enc dec secrets allowed adm ht K core leak adv P)) := by
  simp only [experimentLeak, idealGen, prfIdeal, prfDist, verdict, pure_bind, run_queryAll,
    coreScheme_keygen, coreScheme_pk, prEvent_norm,
    wins_coreScheme len enc dec secrets allowed adm ht core (idealGen K) secrets]
  rw [prEvent_bind_bind_swap]

/-- The PRF step: a win with a key in `P` against `prfGen root F K` has at most the probability
    of a win with a key in `P` against `idealGen K` (uniform item values), plus the PRF
    advantage of `D_A`, plus the distance `rootDist root` of the root from uniform. -/
theorem prf_le [Fintype S] [SampleableType S] (root : ProbComp S) (F : S → J → Y)
    (K : (J → Y) → (D → Y) → Kt) (core : Kt → (Fin E → B) × (Fin E → B)) (leak : Kt → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (P : Kt → Prop) :
    Pr{let w ← experimentLeak
        (coreScheme len enc dec secrets allowed adm ht core (prfGen root F K)) leak adv}[
      wins (coreScheme len enc dec secrets allowed adm ht core (prfGen root F K))
        w.1 w.2.1 w.2.2 ∧ P w.2.1] ≤
      Pr{let w ← experimentLeak
          (coreScheme len enc dec secrets allowed adm ht core (idealGen K)) leak adv}[
        wins (coreScheme len enc dec secrets allowed adm ht core (idealGen K))
          w.1 w.2.1 w.2.2 ∧ P w.2.1] +
      prfAdvantage F (prfDist len enc dec secrets allowed adm ht K core leak adv P) +
      rootDist root := by
  rw [game_prfGen, game_idealGen]
  refine (prEvent_root_le root _).trans (add_le_add ?_ le_rfl)
  have h := game_uniform len enc dec secrets allowed adm ht F K core leak adv P
  rw [game_prfGen] at h
  rw [h]
  exact prfReal_le F _

/-! ## An event of the key alone -/

/-- What the distinguisher `D_R` of an event `R` of the key does with the answers `f`: it draws
    the oracle `H` and accepts when the key `K f H` is in `R`. -/
noncomputable def keyVerdict (K : (J → Y) → (D → Y) → Kt) (R : Kt → Prop) (f : J → Y) :
    ProbComp Prop := do
  let H ← $ᵗ (D → Y)
  return R (K f H)

/-- The distinguisher `D_R` of an event `R` of the key: it queries every item, then
    `keyVerdict`. -/
noncomputable def keyDist (K : (J → Y) → (D → Y) → Kt) (R : Kt → Prop) :
    ProbComp (OTree J Y (ProbComp Prop)) :=
  pure (queryAll (keyVerdict K R))

/-- `D_R` makes one query per item. -/
theorem keyDist_within (K : (J → Y) → (D → Y) → Kt) (R : Kt → Prop) :
    ∀ T ∈ support (keyDist K R), T.Within (Fintype.card J) := by
  intro T hT
  simp only [keyDist, support_pure, Set.mem_singleton_iff] at hT
  exact hT ▸ queryAll_within _

/-- The PRF step for an event of the key alone: under `prfGen root F K` it has at most its
    probability under `idealGen K`, plus the PRF advantage of `D_R`, plus `rootDist root`. -/
theorem keyEvent_prf_le [Fintype S] [SampleableType S] (root : ProbComp S) (F : S → J → Y)
    (K : (J → Y) → (D → Y) → Kt) (R : Kt → Prop) :
    Pr{let H ← $ᵗ (D → Y); let k ← prfGen root F K H}[R k] ≤
      Pr{let H ← $ᵗ (D → Y); let k ← idealGen K H}[R k] + prfAdvantage F (keyDist K R) +
        rootDist root := by
  have hr : ∀ root' : ProbComp S, Pr{let H ← $ᵗ (D → Y); let k ← prfGen root' F K H}[R k] =
      prEvent (root' >>= fun s => keyVerdict K R (F s)) := fun root' => by
    simp only [prfGen, keyVerdict, prEvent_norm]
    rw [prEvent_bind_map_swap]
  have hi : Pr{let H ← $ᵗ (D → Y); let k ← idealGen K H}[R k] =
      prEvent (prfIdeal (keyDist K R)) := by
    simp only [idealGen, prfIdeal, keyDist, keyVerdict, pure_bind, run_queryAll, prEvent_norm]
    rw [prEvent_bind_map_swap]
  have hu : prEvent ($ᵗ S >>= fun s => keyVerdict K R (F s)) =
      prEvent (prfReal F (keyDist K R)) := by
    simp only [prfReal, keyDist, pure_bind, run_queryAll]
  rw [hr, hi]
  refine (prEvent_root_le root _).trans (add_le_add ?_ le_rfl)
  rw [hu]
  exact prfReal_le F _

end game

end Derive

end Introspection.Malleable.Chain
