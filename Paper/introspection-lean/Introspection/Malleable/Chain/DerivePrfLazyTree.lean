import Introspection.Malleable.Chain.DerivePrf
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

/-! A lazily sampling distinguisher for the PRF step, step 1: oracle algorithms
    (`OTree.bind`, `OTree.finSeq`, `OTree.all`), the walks and the commitments as algorithms
    (`walkTree`, `pkTree`) and their bridge to oracle computations (`OTree.simulateQ_toComp`).
    Used by `DerivePrfLazy.lean`. -/
namespace Introspection.Malleable.Chain
open OracleComp OracleSpec
open scoped ENNReal

namespace Derive

/-! ## Composition of oracle algorithms -/

section tree
variable {X Y α β : Type}

/-- Run `T`, then the algorithm `k` of its result, against the same oracle. -/
def OTree.bind : OTree X Y α → (α → OTree X Y β) → OTree X Y β
  | .done a, k => k a
  | .query x next, k => .query x fun y => (next y).bind k

/-- Running `T.bind k` runs `T`, then `k` of its result. -/
theorem OTree.run_bind (f : X → Y) (T : OTree X Y α) (k : α → OTree X Y β) :
    (T.bind k).run f = (k (T.run f)).run f := by
  induction T with
  | done a => rfl
  | query x next ih => simp only [OTree.bind, OTree.run, ih]

/-- A bound on the queries is a bound for every larger number. -/
theorem OTree.Within.mono {T : OTree X Y α} {q q' : ℕ} (h : T.Within q) (hq : q ≤ q') :
    T.Within q' := by
  induction h generalizing q' with
  | done a q => exact .done a q'
  | query x next q _ ih =>
    obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
    exact .query x next q'' fun y => ih y (by omega)

/-- The queries of `T.bind k` are those of `T` and those of `k`. -/
theorem OTree.Within.bind {T : OTree X Y α} {k : α → OTree X Y β} {q r : ℕ} (hT : T.Within q)
    (hk : ∀ a, (k a).Within r) : (T.bind k).Within (q + r) := by
  induction hT with
  | done a q => exact (hk a).mono (Nat.le_add_left r q)
  | query x next q _ ih =>
    rw [show q + 1 + r = q + r + 1 by omega]
    exact .query _ _ _ fun y => ih y

/-- The results of `n` algorithms, run one after the other. -/
def OTree.finSeq : (n : ℕ) → (Fin n → OTree X Y α) → OTree X Y (Fin n → α)
  | 0, _ => .done Fin.elim0
  | n + 1, T => (T 0).bind fun a => (OTree.finSeq n fun i => T i.succ).bind fun r =>
      .done (Fin.cons a r)

/-- `finSeq` returns the results of the algorithms. -/
theorem OTree.run_finSeq (f : X → Y) : ∀ (n : ℕ) (T : Fin n → OTree X Y α),
    (OTree.finSeq n T).run f = fun i => (T i).run f
  | 0, T => funext fun i => i.elim0
  | n + 1, T => by
    funext i
    simp only [OTree.finSeq, OTree.run_bind, OTree.run_finSeq f n, OTree.run]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- `finSeq` queries at most the sum of the bounds of the algorithms. -/
theorem OTree.finSeq_within : ∀ (n : ℕ) (T : Fin n → OTree X Y α) (q : Fin n → ℕ),
    (∀ i, (T i).Within (q i)) → (OTree.finSeq n T).Within (∑ i, q i)
  | 0, T, q, _ => by simpa [OTree.finSeq] using OTree.Within.done (Fin.elim0 : Fin 0 → α) 0
  | n + 1, T, q, h => by
    rw [Fin.sum_univ_succ]
    refine (h 0).bind fun a => ?_
    exact (((OTree.finSeq_within n (fun i => T i.succ) (fun i => q i.succ) fun i => h i.succ).bind
      fun r => OTree.Within.done (Fin.cons a r : Fin (n + 1) → α) 0)).mono (Nat.add_zero _).le

/-- Run the algorithms `T 0, ..., T (n - 1)`; true when all of them return true. -/
def OTree.all (n : ℕ) (T : Fin n → OTree X Y Prop) : OTree X Y Prop :=
  (OTree.finSeq n T).bind fun ps => .done (∀ i, ps i)

/-- Run the algorithms `T 0, ..., T (n - 1)`; true when one of them returns true. -/
def OTree.any (n : ℕ) (T : Fin n → OTree X Y Prop) : OTree X Y Prop :=
  (OTree.finSeq n T).bind fun ps => .done (∃ i, ps i)

theorem OTree.run_all (f : X → Y) (n : ℕ) (T : Fin n → OTree X Y Prop) :
    (OTree.all n T).run f = ∀ i, (T i).run f := by
  simp [OTree.all, OTree.run_bind, OTree.run_finSeq, OTree.run]

theorem OTree.run_any (f : X → Y) (n : ℕ) (T : Fin n → OTree X Y Prop) :
    (OTree.any n T).run f = ∃ i, (T i).run f := by
  simp [OTree.any, OTree.run_bind, OTree.run_finSeq, OTree.run]

/-- `all` of `n` algorithms of at most `L` queries each queries at most `n * L` points. -/
theorem OTree.all_within {n L : ℕ} {T : Fin n → OTree X Y Prop} (h : ∀ i, (T i).Within L) :
    (OTree.all n T).Within (n * L) := by
  unfold OTree.all
  simpa using (OTree.finSeq_within n T (fun _ => L) h).bind
    (k := fun ps => (OTree.done (∀ i, ps i) : OTree X Y Prop)) (r := 0) fun _ => .done _ 0

/-- `any` of `n` algorithms of at most `L` queries each queries at most `n * L` points. -/
theorem OTree.any_within {n L : ℕ} {T : Fin n → OTree X Y Prop} (h : ∀ i, (T i).Within L) :
    (OTree.any n T).Within (n * L) := by
  unfold OTree.any
  simpa using (OTree.finSeq_within n T (fun _ => L) h).bind
    (k := fun ps => (OTree.done (∃ i, ps i) : OTree X Y Prop)) (r := 0) fun _ => .done _ 0

end tree

/-! ## The walks and the commitments as oracle algorithms -/

section chain
variable {B D Y : Type} {E : ℕ} (len : Fin E → ℕ) (enc : Fin E → ℕ → B → D)
  (dec : Fin E → ℕ → Y → B)

/-- The walk of `j` links of entry `e` from depth `d`, as an oracle algorithm: link `d + i`
    queries `enc e (d + i) b` and reads the answer through `dec e (d + i)`. -/
def walkTree (e : Fin E) : ℕ → ℕ → B → OTree D Y B
  | _, 0, b => .done b
  | d, j + 1, b => .query (enc e d b) fun y => walkTree e (d + 1) j (dec e d y)

/-- Against the table `H`, `walkTree` computes `walk`. -/
theorem run_walkTree (H : D → Y) (e : Fin E) :
    ∀ (j d : ℕ) (b : B), (walkTree enc dec e d j b).run H = walk enc dec H e d j b
  | 0, _, _ => rfl
  | j + 1, d, b => by
    simp only [walkTree, OTree.run, run_walkTree H e j, walk_succ']

/-- A walk of `j` links queries `j` points. -/
theorem walkTree_within (e : Fin E) :
    ∀ (j d : ℕ) (b : B), (walkTree enc dec e d j b : OTree D Y B).Within j
  | 0, _, _ => .done _ _
  | j + 1, d, _ => .query _ _ _ fun _ => walkTree_within e j (d + 1) _

/-- The commitments `pkOf len enc dec H x` as an oracle algorithm: the chains of the entries,
    one after the other. -/
def pkTree (x : Fin E → B) : OTree D Y (Fin E → B) :=
  OTree.finSeq E fun e => walkTree enc dec e 0 (len e) (x e)

/-- Against the table `H`, `pkTree` computes the commitments `pkOf`. -/
theorem run_pkTree (H : D → Y) (x : Fin E → B) :
    (pkTree len enc dec x).run H = pkOf len enc dec H x := by
  simp only [pkTree, OTree.run_finSeq, run_walkTree]
  rfl

/-- The commitments query one point per link: the sum of the chain lengths. -/
theorem pkTree_within (x : Fin E → B) :
    (pkTree len enc dec x : OTree D Y (Fin E → B)).Within (∑ e, len e) :=
  OTree.finSeq_within E _ len fun e => walkTree_within enc dec e (len e) 0 (x e)

/-- `E * L` queries when every chain has at most `L` links. -/
theorem pkTree_within_of_le {L : ℕ} (hL : ∀ e, len e ≤ L) (x : Fin E → B) :
    (pkTree len enc dec x : OTree D Y (Fin E → B)).Within (E * L) := by
  refine (pkTree_within len enc dec x).mono ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ len L fun e _ => hL e

end chain

/-! ## From oracle algorithms to oracle computations -/

section bridge
variable {D Y α : Type}

/-- The oracle algorithm as an oracle computation with a hash oracle `D →ₒ Y` beside the
    uniform one: each query is a query of the hash oracle. -/
def OTree.toComp : OTree D Y α → OracleComp (unifSpec + (D →ₒ Y)) α
  | .done a => pure a
  | .query x next =>
    (liftM ((unifSpec + (D →ₒ Y)).query (Sum.inr x)) : OracleComp (unifSpec + (D →ₒ Y)) Y) >>=
      fun y => (next y).toComp

/-- Answering the hash queries with a fixed function `H` runs the algorithm against `H`. -/
theorem OTree.simulateQ_toComp (H : D → Y) (T : OTree D Y α) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H : QueryImpl (D →ₒ Y) Id)) T.toComp =
      pure (T.run H) := by
  induction T with
  | done a => simp [OTree.toComp, OTree.run]
  | query x next ih =>
    have h : (unifFwdAnswerImpl (QueryImpl.ofFn H : QueryImpl (D →ₒ Y) Id)) (Sum.inr x) =
        (pure (H x) : ProbComp Y) := by
      simp [unifFwdAnswerImpl]
      rfl
    simp only [OTree.toComp, OTree.run, simulateQ_bind, simulateQ_spec_query, h, pure_bind, ih]

end bridge

end Derive
end Introspection.Malleable.Chain
