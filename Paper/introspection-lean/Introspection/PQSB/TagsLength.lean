import Introspection.PQSB.TagsBasic
import Introspection.PQSB.ScriptPoolLength

/-! The length of the witness of a run of the lock with tags, and the witness items as labels.

    * `tags_length`: every event changes the stack length by `-2` (a tag: the fetches `0`, the
      join `+1`, the variable `OP_ROLL` `-1`, `<d> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY` `-2`;
      a lookup: `-2`, with its fetch `0` for `free`), so with the pushes `+n`, the drops
      `-(n - h - c)`, the gates `-4h` and the final `0`, a run that does not fail ends with
      `5h + c` items fewer than its witness (`step_length`, `run_length`). Any join digit
      gives `+1`, so no `Ok` is needed.
    * `tagLabels_val`: the labels of `tagLabels` are the places `0, ..., 5h + c - 1` of the
      witness, in order.
    * `keptLabels_val`: the items of `keptLabels` are those that `kept w 0 h` lists. -/
namespace Introspection.PQSB.Script

/-! ## The change of the stack length of the events -/

private theorem fetchOps_delta (n : ℕ) : ∀ (qs : List ℕ) (σ : TState),
    ((fetchOps n qs σ).map Op.delta).sum = 0
  | [], _ => by simp [fetchOps]
  | _ :: qs, _ => by
    simp only [fetchOps, List.map_cons, List.sum_cons, numOp_delta, fetchOps_delta n qs]
    simp [Op.delta]

private theorem joinOps_delta (j : ℕ) : ((joinOps j).map Op.delta).sum = 1 := by
  unfold joinOps
  split <;> simp [Op.delta]

/-- A step changes the stack length by `-2`, from any state, with any join digit. -/
private theorem stepOps_delta (n : ℕ) (σ : TState) (st : TStep) :
    ((stepOps n σ st).map Op.delta).sum = -2 := by
  cases st with
  | tag _ _ _ _ =>
    simp only [stepOps, List.map_append, List.sum_append, fetchOps_delta, joinOps_delta,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, numOp_delta]
    simp [Op.delta]
  | look _ _ =>
    simp only [stepOps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, numOp_delta]
    simp [Op.delta]
  | free _ _ =>
    simp only [stepOps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, numOp_delta]
    simp [Op.delta]

private theorem selOps_delta (n : ℕ) : ∀ (sts : List TStep) (σ : TState),
    ((selOps n sts σ).map Op.delta).sum = -2 * (sts.length : ℤ)
  | [], _ => by simp [selOps]
  | _ :: sts, _ => by
    simp only [selOps, List.map_append, List.sum_append, stepOps_delta, selOps_delta n sts,
      List.length_cons]
    omega

private theorem length_eq_countP (sts : List TStep) :
    sts.length = sts.countP TStep.isLookup + sts.countP fun st => !st.isLookup := by
  induction sts with
  | nil => simp
  | cons st sts ih =>
    simp only [List.length_cons, List.countP_cons]
    cases st.isLookup <;> simp <;> omega

private theorem plan_length (L : TagLayout) : L.plan.length = L.h + L.c :=
  length_eq_countP L.plan

private theorem tagsSel_delta (n : ℕ) (L : TagLayout) :
    ((tagsSel n L).map Op.delta).sum = -2 * ((L.h + L.c : ℕ) : ℤ) := by
  rw [tagsSel, selOps_delta, plan_length]

private theorem tagsLock_delta {n : ℕ} (p : Fin n → Bytes) (pub : Bytes) (lims : List ℕ)
    (L : TagLayout) (hh : lims.length = L.h) (hn : L.h + L.c ≤ n) :
    ((tagsLock p pub lims L).map Op.delta).sum = -((5 * L.h + L.c : ℕ) : ℤ) := by
  simp only [tagsLock, List.map_append, List.sum_append, pushes_delta, tagsSel_delta,
    gates_delta, replicate_delta, List.length_ofFn, Op.delta, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-! ## No `OP_CHECKMULTISIG(VERIFY)` in the lock -/

private theorem fetchOps_fixed (n : ℕ) : ∀ (qs : List ℕ) (σ : TState),
    ∀ o ∈ fetchOps n qs σ, o.Fixed
  | [], _, o, ho => by simp [fetchOps] at ho
  | _ :: qs, _, o, ho => by
    simp only [fetchOps, List.mem_cons] at ho
    rcases ho with rfl | rfl | ho
    · simp [Op.Fixed, numOp_ne_checkMultiSig, numOp_ne_checkMultiSigVerify]
    · simp [Op.Fixed]
    · exact fetchOps_fixed n qs _ o ho

private theorem joinOps_fixed (j : ℕ) : ∀ o ∈ joinOps j, o.Fixed := by
  unfold joinOps
  split <;> simp [Op.Fixed]

private theorem stepOps_fixed (n : ℕ) (σ : TState) (st : TStep) :
    ∀ o ∈ stepOps n σ st, o.Fixed := by
  intro o ho
  cases st with
  | tag _ qs j _ =>
    simp only [stepOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with (ho | ho) | rfl | rfl | rfl | rfl | rfl
    · exact fetchOps_fixed n qs σ o ho
    · exact joinOps_fixed j o ho
    all_goals simp [Op.Fixed, numOp_ne_checkMultiSig, numOp_ne_checkMultiSigVerify]
  | look _ _ =>
    simp only [stepOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      simp [Op.Fixed, numOp_ne_checkMultiSig, numOp_ne_checkMultiSigVerify]
  | free _ _ =>
    simp only [stepOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Op.Fixed, numOp_ne_checkMultiSig, numOp_ne_checkMultiSigVerify]

private theorem selOps_fixed (n : ℕ) : ∀ (sts : List TStep) (σ : TState),
    ∀ o ∈ selOps n sts σ, o.Fixed
  | [], _, o, ho => by simp [selOps] at ho
  | st :: sts, σ, o, ho => by
    simp only [selOps, List.mem_append] at ho
    rcases ho with ho | ho
    · exact stepOps_fixed n σ st o ho
    · exact selOps_fixed n sts _ o ho

private theorem tagsLock_fixed {n : ℕ} (p : Fin n → Bytes) (pub : Bytes) (lims : List ℕ)
    (L : TagLayout) : ∀ o ∈ tagsLock p pub lims L, o.Fixed := by
  intro o ho
  simp only [tagsLock, List.mem_append, List.mem_flatMap, List.mem_replicate, pushes,
    List.mem_map] at ho
  rcases ho with ((((ho | ho) | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨l, -, ho⟩) | ho
  · obtain ⟨b, -, rfl⟩ := ho
    simp [Op.Fixed]
  · exact selOps_fixed n _ _ o ho
  · simp [Op.Fixed]
  · simp [Op.Fixed]
  · exact segwitGate_fixed l o ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> simp [Op.Fixed]

/-- A run of the lock with tags that does not fail ends with `5h + c` items fewer than its
    witness has.

    Proof: `run_length` sums the `Op.delta` of the opcodes (`tagsLock_fixed`: no
    `OP_CHECKMULTISIG(VERIFY)`), and `tagsLock_delta` sums them over the lock. -/
theorem tags_length {n : ℕ} (env : Env) (p : Fin n → Bytes) (pub : Bytes) (lims : List ℕ)
    (L : TagLayout) (hh : lims.length = L.h) (hn : L.h + L.c ≤ n) (w : Stack) {s : Stack}
    (hrun : run env 0 (tagsLock p pub lims L) w = some s) :
    s.length + 5 * L.h + L.c = w.length := by
  have h := run_length (tagsLock_fixed p pub lims L) hrun
  rw [tagsLock_delta p pub lims L hh hn] at h
  omega

/-! ## The witness items as labels -/

/-- The groups' items `5i, ..., 5i + 4`, `i < h`, in order, are the places `0, ..., 5h - 1`. -/
private theorem flatMap_range_five : ∀ h : ℕ,
    (List.range h).flatMap (fun i => [5 * i, 5 * i + 1, 5 * i + 2, 5 * i + 3, 5 * i + 4]) =
      List.range (5 * h)
  | 0 => rfl
  | h + 1 => by
    have e5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
    rw [List.range_succ, List.flatMap_append, flatMap_range_five h,
      show 5 * (h + 1) = 5 * h + 5 by omega, List.range_add, e5]
    simp

private theorem map_reverse_range {β : Type} (F : ℕ → β) (c : ℕ) :
    (List.range c).reverse.map (fun g => F (c - 1 - g)) = (List.range c).map F := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have hn : n < c := by simpa using h2
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    congr 1
    omega

/-- The places of the labels of `tagLabels` are `0, ..., 5h + c - 1`, in order. -/
private theorem tagLabels_at (h c : ℕ) :
    (tagLabels h c).map (TLabel.at h c) = List.range (5 * h + c) := by
  unfold tagLabels
  rw [List.map_append, List.map_flatMap, List.range_add]
  congr 1
  · have e : ∀ a : ℕ, [TLabel.idx a, .B a, .H a, .A a, .T a].map (TLabel.at h c) =
        [5 * a, 5 * a + 1, 5 * a + 2, 5 * a + 3, 5 * a + 4] := fun _ => rfl
    simp only [e]
    exact flatMap_range_five h
  · rw [List.map_map]
    exact map_reverse_range (fun x => 5 * h + x) c

private theorem map_getD_range {m : ℕ} (w : Stack) (hm : m ≤ w.length) :
    (List.range m).map (fun k => w.getD k empty) = w.take m := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_take]
    omega
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    exact (List.getElem_eq_getD empty).symm

/-- The witness, top first, is the items of `tagLabels` and then its rest. -/
theorem tagLabels_val (h c : ℕ) (w : Stack) (hw : 5 * h + c ≤ w.length) :
    (tagLabels h c).map (TLabel.val h c w) ++ w.drop (5 * h + c) = w := by
  have h1 : (tagLabels h c).map (TLabel.val h c w) = w.take (5 * h + c) := by
    have h2 : TLabel.val h c w = (fun k => w.getD k empty) ∘ TLabel.at h c := rfl
    rw [h2, ← List.map_map, tagLabels_at]
    exact map_getD_range w hw
  rw [h1, List.take_append_drop]

/-- The items of `keptLabels` are those that the gates check. -/
theorem keptLabels_val (h c : ℕ) (w : Stack) :
    (keptLabels h).map (TLabel.val h c w) = kept w 0 h := by
  simp [keptLabels, kept, grp, TLabel.val, TLabel.at, List.map_flatMap]

end Introspection.PQSB.Script
