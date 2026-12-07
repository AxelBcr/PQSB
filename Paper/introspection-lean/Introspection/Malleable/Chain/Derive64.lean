import Introspection.Malleable.Chain.DeriveBasic
import Introspection.Malleable.Chain.Lemmas

/-! Seed derivation with values of 64 bytes, for keys of any type: what `Chain/DeriveHit.lean`
    needs when one evaluation of the hash function is read through several points of the oracle.

    A value of 64 bytes (the BIP-39 seed, the root of the Favilla KEY) is modelled as two answers
    of 32 bytes at two points of the same input, its two halves. One query of the real function
    returns both halves; in the model the adversary pays one query per half. `Reads whole T q a`
    counts the values that the tree `a` reads, not its queries: `whole x` is the value of the
    point `x` (the same for the two halves of a 64-byte value), and a query of a value already
    read is free.

    * `Reads`, `card_reads_le`: a run of a tree that reads at most `q` values beyond `T` queries
      points of at most `q` values outside `T`.
    * `hitReads_le`: in `Derive.swapGame`, the adversary queries a point `pt s j` of the seed with
      probability at most `Q·κ` when it reads at most `Q` values, the value of a point of a seed
      determines the seed, and the seed takes each value with probability at most `κ`. This is
      `Derive.hit_le` with values in place of queries; it is what lets one query read both
      halves.
    * `pairDraw`: a uniform value of 64 bytes, two independent uniform halves; it takes each
      value with probability `1/|Y|^2` (`prEvent_pairDraw`).

    The interface of the code. An adversary of the code queries inputs `r : R` and receives a
    pair `pairOracle pts H r = (H (pts r).1, H (pts r).2)`: the answers of the model's oracle at
    the two points `pts r` (the two halves of a 64-byte value, or one point twice). It is a tree
    `Tree R (V × V) N S t`; `runPair` and `winsPair` run it against the scheme, its requests
    signed under `H`.
    * `pairTree pts a`: the tree of the model that asks the two points of each query of `a`, one
      after the other. `runPair_eq`, `winsPair_iff`: its run is the run of `a`.
    * `within_pairTree`, `reads_pairTree`: when `a` makes at most `Q` queries, `pairTree pts a`
      makes at most `2·Q` and reads at most `Q` values, provided the two points of an input
      have the same value (`whole`). `pairTree_map`: the same for the support of an
      adversary. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Derive
open Fav

/-! ## Values read by a tree -/

/-- `Reads whole T q a`: on every path, the tree `a` reads at most `q` values beyond those of `T`.
    A query at the point `x` reads the value `whole x`; a query of a value already read is
    free. -/
inductive Reads {X V N S R : Type} {t : ℕ} [DecidableEq R] (whole : X → R) :
    Finset R → ℕ → Tree X V N S t → Prop where
  | done (T : Finset R) (q : ℕ) (n : Fin t → N) (s : Fin t → S) : Reads whole T q (.done n s)
  | old (T : Finset R) (q : ℕ) (x : X) (next : V → Tree X V N S t) (hx : whole x ∈ T) :
      (∀ v, Reads whole T q (next v)) → Reads whole T q (.query x next)
  | new (T : Finset R) (q : ℕ) (x : X) (next : V → Tree X V N S t) :
      (∀ v, Reads whole (insert (whole x) T) q (next v)) → Reads whole T (q + 1) (.query x next)
  | request (T : Finset R) (q : ℕ) (i : Fin t) (n : N) (next : S → Tree X V N S t) :
      (∀ s, Reads whole T q (next s)) → Reads whole T q (.request i n next)

/-- A run of a tree that reads at most `q` values beyond `T` queries points of at most `q`
    values outside `T`. -/
theorem card_reads_le {X V K P N S R : Type} {t : ℕ} [DecidableEq R] (whole : X → R)
    (sch : Scheme X V K P N S t) (H : X → V) (k : K) {T : Finset R} {q : ℕ}
    {a : Tree X V N S t} (h : Reads whole T q a) (τ : Requests N S t) :
    (((queries sch H k a τ).map whole).toFinset \ T).card ≤ q := by
  induction h generalizing τ with
  | done => simp [queries]
  | old T q x next hx _ ih =>
    simp only [queries, List.map_cons, List.toFinset_cons]
    rw [Finset.insert_sdiff_of_mem _ hx]
    exact ih _ τ
  | new T q x next _ ih =>
    simp only [queries, List.map_cons, List.toFinset_cons]
    calc _ ≤ (insert (whole x) ((((queries sch H k (next (H x)) τ).map whole).toFinset \
            insert (whole x) T))).card := by
          refine Finset.card_le_card fun y hy => ?_
          simp only [Finset.mem_sdiff, Finset.mem_insert] at hy ⊢
          tauto
      _ ≤ _ := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _ τ))
  | request T q i n next _ ih =>
    simp only [queries]
    split
    · exact ih _ _
    · simp

/-! ## Points of a seed, counted by value -/

section seed
variable {S J D R : Type} [DecidableEq R] (seed : ProbComp S) (pt : S → J → D) (whole : D → R)

/-- A list of points meets the points of the seed with probability at most the number of values
    that it reads times `κ`, when the value of a point of a seed determines the seed. -/
theorem prEvent_pt_reads_le (hpt : ∀ s j s' j', whole (pt s j) = whole (pt s' j') → s = s')
    (κ : ℝ≥0∞) (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ) (l : List D) :
    Pr{let s ← seed}[∃ j, pt s j ∈ l] ≤ ((l.map whole).toFinset.card : ℝ≥0∞) * κ := by
  have h1 : ∀ r : R, Pr{let s ← seed}[∃ j, whole (pt s j) = r] ≤ κ := by
    intro r
    by_cases h : ∃ s₀ j₀, whole (pt s₀ j₀) = r
    · obtain ⟨s₀, j₀, rfl⟩ := h
      exact (prEvent_mono _ _ (fun s => s = s₀) fun s ⟨j, hj⟩ => hpt s j s₀ j₀ hj).trans (hκ s₀)
    · exact (prEvent_eq_zero_of_forall_not _ _ fun s ⟨j, hj⟩ => h ⟨s, j, hj⟩).le.trans zero_le
  let r := (l.map whole).dedup
  calc Pr{let s ← seed}[∃ j, pt s j ∈ l]
      ≤ Pr{let s ← seed}[∃ n : Fin r.length, ∃ j, whole (pt s j) = r.get n] :=
        prEvent_mono _ _ _ fun s ⟨j, hj⟩ => by
          have hr : whole (pt s j) ∈ r := List.mem_dedup.mpr (List.mem_map.mpr ⟨_, hj, rfl⟩)
          exact (List.mem_iff_get.mp hr).imp fun _ hn => ⟨j, hn.symm⟩
    _ ≤ Fintype.card (Fin r.length) * κ := prEvent_exists_le_card_mul _ _ fun _ => h1 _
    _ = _ := by rw [Fintype.card_fin, List.card_toFinset]

end seed

/-! ## A query at a point of the seed, counted by value -/

section hit
variable {S J Kt Λ B D Y R : Type} {E t : ℕ}
  [Fintype D] [DecidableEq D] [Fintype J] [SampleableType Y] [DecidableEq B] [DecidableEq R]
  (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D) (dec : Fin E → ℕ → Y → B)
  (secrets : ProbComp (Fin E → B)) (seed : ProbComp S) (pt : S → J → D)
  (allowed : (Fin t → Option (Sel E)) → Fin t → Sel E → Bool)
  (adm : (Fin t → Sel E) → Bool) (ht : 0 < t)

/-- The adversary queries a point of the seed with probability at most `Q·κ` when it reads at
    most `Q` values (`Derive.hit_le`, with values in place of queries). -/
theorem hitReads_le (whole : D → R)
    (hpt : ∀ s j s' j', whole (pt s j) = whole (pt s' j') → s = s') (κ : ℝ≥0∞)
    (hκ : ∀ s₀, Pr{let s ← seed}[s = s₀] ≤ κ) (K : (J → Y) → (D → Y) → Kt)
    (core : Kt → (Fin E → B) × (Fin E → B)) (leak : Kt → Λ)
    (adv : Adversary D Y ((Fin E → B) × Λ) (Sel E) B t) (Q : ℕ)
    (hR : ∀ p, ∀ a ∈ support (adv p), Reads whole ∅ Q a) :
    Pr{let w ← swapGame seed K core leak adv}[
      SwapHit len enc dec secrets allowed adm ht core pt K w.1 w.2.1 w.2.2.1 w.2.2.2] ≤
      (Q : ℝ≥0∞) * κ := by
  simp only [swapGame, SwapHit, prEvent_norm]
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun H _ => ?_
  rw [prEvent_bind_bind_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun u _ => ?_
  rw [prEvent_bind_map_swap]
  refine CommitReveal.prEvent_bind_le _ _ fun a ha => ?_
  refine (prEvent_pt_reads_le seed pt whole hpt κ hκ _).trans ?_
  gcongr
  have h := card_reads_le whole (Chain.scheme len enc dec secrets allowed adm ht) H
    (core (K u H)) (hR _ a ha) Requests.empty
  rw [Finset.sdiff_empty] at h
  exact_mod_cast h

end hit

/-! ## Uniform values of 64 bytes -/

/-- A uniform value of 64 bytes: two independent uniform halves. -/
noncomputable def pairDraw {Y : Type} [SampleableType Y] : ProbComp (Y × Y) :=
  (fun u => (u false, u true)) <$> draw Bool Y

/-- A uniform value of 64 bytes takes each value with probability `1/|Y|^2`. -/
theorem prEvent_pairDraw {Y : Type} [Fintype Y] [SampleableType Y] (c : Y × Y) :
    Pr{let k ← pairDraw}[k = c] = ((Fintype.card Y : ℝ≥0∞) ^ 2)⁻¹ := by
  have h : ∀ u : Bool → Y,
      ((u false, u true) = c) = (u = fun b => if b then c.2 else c.1) := fun u =>
    propext ⟨fun h => funext fun b => by cases b <;> simp [← h],
      fun h => by subst h; rfl⟩
  simp only [pairDraw, draw, prEvent_map, h]
  rw [@SampleableType.prEvent_uniformSample_eq_singleton (Bool → Y) instSampleableTypePiFintype]
  simp

/-! ## The interface of the code: one query returns both halves -/

section pair
variable {X V K P N S R : Type} {t : ℕ}

/-- The answer of the interface at the input `r`: the answers of the oracle `H` of the model
    at the two points `pts r`. -/
def pairOracle (pts : R → X × X) (H : X → V) (r : R) : V × V := (H (pts r).1, H (pts r).2)

/-- The tree of the model that asks, for each query `r` of the tree `a` of the interface, the
    two points `pts r`, one after the other. -/
def pairTree (pts : R → X × X) : Tree R (V × V) N S t → Tree X V N S t
  | .done n s => .done n s
  | .query r next =>
    .query (pts r).1 fun v₁ => .query (pts r).2 fun v₂ => pairTree pts (next (v₁, v₂))
  | .request i n next => .request i n fun s => pairTree pts (next s)

/-- Run the tree `a` of the interface against the key `k`: its queries are answered by
    `pairOracle pts H`, its requests signed under `H`, as in `run`. -/
def runPair (sch : Scheme X V K P N S t) (pts : R → X × X) (H : X → V) (k : K) :
    Tree R (V × V) N S t → Requests N S t →
      Option ((Fin t → N) × (Fin t → S) × Requests N S t)
  | .done n s, τ => some (n, s, τ)
  | .query r next, τ => runPair sch pts H k (next (pairOracle pts H r)) τ
  | .request i n next, τ =>
    if (τ i).isNone && sch.allowed τ.asked i n then
      runPair sch pts H k (next (sch.sign H k i n))
        (Function.update τ i (some (n, sch.sign H k i n)))
    else none

/-- The tree `a` of the interface wins: as `wins`, for `runPair`. -/
def winsPair (sch : Scheme X V K P N S t) (pts : R → X × X) (H : X → V) (k : K)
    (a : Tree R (V × V) N S t) : Prop :=
  ∃ n s τ, runPair sch pts H k a Requests.empty = some (n, s, τ) ∧
    sch.verify H (sch.pk k) n s = true ∧ (n, s) ∉ sch.mall H (sch.pk k) τ

/-- The run of a tree of the interface is the run of its tree of the model. -/
theorem runPair_eq (sch : Scheme X V K P N S t) (pts : R → X × X) (H : X → V) (k : K)
    (a : Tree R (V × V) N S t) (τ : Requests N S t) :
    runPair sch pts H k a τ = run sch H k (pairTree pts a) τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query r next ih => exact ih _ τ
  | request i n next ih =>
    simp only [runPair, pairTree, run]
    split
    · exact ih _ _
    · rfl

theorem winsPair_iff (sch : Scheme X V K P N S t) (pts : R → X × X) (H : X → V) (k : K)
    (a : Tree R (V × V) N S t) : winsPair sch pts H k a ↔ wins sch H k (pairTree pts a) := by
  unfold winsPair wins
  rw [runPair_eq]

/-- A tree of the interface with at most `q` queries gives a tree of the model with at most
    `2·q`. -/
theorem within_pairTree (pts : R → X × X) {a : Tree R (V × V) N S t} {q : ℕ}
    (h : a.Within q) : (pairTree pts a).Within (2 * q) := by
  induction a generalizing q with
  | done n s => exact .done _ _ _
  | query r next ih =>
    cases h with
    | query _ _ q hq =>
      rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring]
      exact .query _ _ _ fun v₁ => .query _ _ _ fun v₂ => ih (v₁, v₂) (hq _)
  | request i n next ih =>
    cases h with
    | request _ _ _ _ hq => exact .request _ _ _ _ fun s => ih s (hq s)

/-- A tree of the interface with at most `q` queries gives a tree of the model that reads at
    most `q` values, when the two points of an input have the same value. -/
theorem reads_pairTree {R' : Type} [DecidableEq R'] (whole : X → R') (pts : R → X × X)
    (hw : ∀ r, whole (pts r).2 = whole (pts r).1) {a : Tree R (V × V) N S t} {q : ℕ}
    (h : a.Within q) (T : Finset R') : Reads whole T q (pairTree pts a) := by
  induction a generalizing q T with
  | done n s => exact .done _ _ _ _
  | query r next ih =>
    cases h with
    | query _ _ q hq =>
      refine .new _ _ _ _ fun v₁ => .old _ _ _ _ ?_ fun v₂ => ih (v₁, v₂) (hq _) _
      rw [hw]
      exact Finset.mem_insert_self _ _
  | request i n next ih =>
    cases h with
    | request _ _ _ _ hq => exact .request _ _ _ _ _ fun s => ih s (hq s) T

/-- The trees of the model of an adversary of the interface with at most `Q` queries make at
    most `2·Q` queries and read at most `Q` values. -/
theorem pairTree_map {Pk R' : Type} [DecidableEq R'] (whole : X → R') (pts : R → X × X)
    (hw : ∀ r, whole (pts r).2 = whole (pts r).1) (adv : Pk → ProbComp (Tree R (V × V) N S t))
    {Q : ℕ} (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    (∀ p, ∀ a ∈ support (pairTree pts <$> adv p), a.Within (2 * Q)) ∧
      ∀ p, ∀ a ∈ support (pairTree pts <$> adv p), Reads whole ∅ Q a := by
  refine ⟨fun p a ha => ?_, fun p a ha => ?_⟩ <;>
  · rw [support_map, Set.mem_image] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    first
    | exact within_pairTree pts (hQ p a ha)
    | exact reads_pairTree whole pts hw (hQ p a ha) ∅

end pair

end Derive

end Introspection.Malleable.Chain
