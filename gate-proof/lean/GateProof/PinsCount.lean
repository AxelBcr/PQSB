/-
The count of arrangements of the lock with pins: `p2wsh_pins.arrangements`, in Lean.

A spend shows `h` openings. A party that has them may try to place them at the positions in any
order. `orders l` lists every order of a list, each element first in turn. `pwalk` is the walk of
the picks over the pool for one order: position `i` takes its entry out of the entries left; a
pinned position (`i < k`) then needs the entry `i` places below it to be one of the entries `T`
whose tag the party has, and takes it out too. The count is the number of orders for which the walk
gets through:

    arrangements k T G pool rem = (orders rem).countP (pwalk k T G 0 pool)

* `orders_perm`, `mem_orders`, `orders_nodup`, `orders_length`: `orders l` is every rearrangement
  of `l`, each once, `l.length!` of them.
* `prefixes`: the admitted prefixes, the choices of openings for the `k` pinned positions with which
  every pin finds an entry of `T` and no pin takes the entry of an opening still to be placed.
* `arrangements_eq`: **the count is `(h - k)!` times the number of admitted prefixes**, and
  `arrangements_ge`: at least `(h - k)!` when some order is admitted.
-/
import Mathlib

namespace Gate

open scoped Classical

/-! ### Every order of a list -/

section orders

variable {β : Type*} [DecidableEq β]

/-- Every order of a list: each element first in turn, then every order of the rest. -/
def orders : List β → List (List β)
  | [] => [[]]
  | a :: l => (a :: l).attach.flatMap fun x => (orders ((a :: l).erase x.1)).map (x.1 :: ·)
termination_by l => l.length
decreasing_by
  rw [List.length_erase_of_mem x.2]
  simp

theorem orders_cons (a : β) (l : List β) :
    orders (a :: l) =
      (a :: l).attach.flatMap fun x => (orders ((a :: l).erase x.1)).map (x.1 :: ·) := by
  rw [orders]

/-- Every order of `l` is a rearrangement of `l`. -/
theorem orders_perm : ∀ (l : List β) (σ : List β), σ ∈ orders l → σ.Perm l
  | [], σ, h => by simp [orders] at h; subst h; rfl
  | a :: l, σ, h => by
    rw [orders_cons] at h
    simp only [List.mem_flatMap, List.mem_attach, true_and, List.mem_map] at h
    obtain ⟨⟨x, hx⟩, τ, hτ, rfl⟩ := h
    have := orders_perm ((a :: l).erase x) τ hτ
    exact (List.Perm.cons x this).trans (List.perm_cons_erase hx).symm
termination_by l => l.length
decreasing_by
  rw [List.length_erase_of_mem hx]
  simp

/-- Every rearrangement of a list without repeats is an order of it. -/
theorem mem_orders : ∀ (l : List β) (σ : List β), l.Nodup → σ.Perm l → σ ∈ orders l
  | [], σ, _, h => by simp [List.perm_nil.mp h, orders]
  | a :: l, σ, hnd, h => by
    rw [orders_cons]
    match σ, h with
    | [], h => exact absurd h.length_eq (by simp)
    | x :: τ, h =>
      have hx : x ∈ a :: l := h.subset (List.mem_cons_self)
      simp only [List.mem_flatMap, List.mem_attach, true_and, List.mem_map]
      refine ⟨⟨x, hx⟩, τ, ?_, rfl⟩
      have hτ : τ.Perm ((a :: l).erase x) :=
        (List.perm_cons x).mp (h.trans (List.perm_cons_erase hx))
      exact mem_orders ((a :: l).erase x) τ (hnd.erase x) hτ
termination_by l => l.length
decreasing_by
  rw [List.length_erase_of_mem hx]
  simp

theorem orders_nodup : ∀ (l : List β), l.Nodup → (orders l).Nodup
  | [], _ => by simp [orders]
  | a :: l, hnd => by
    rw [orders_cons]
    refine List.nodup_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
    · exact (orders_nodup ((a :: l).erase x.1) (hnd.erase x.1)).map (fun _ _ h => List.cons_injective h)
    · refine List.Nodup.pairwise_of_forall_ne (List.nodup_attach.mpr hnd) ?_
      intro x _ y _ hxy
      simp only [Function.onFun, List.disjoint_left, List.mem_map]
      rintro σ ⟨τ, -, rfl⟩ ⟨τ', -, h⟩
      exact hxy (Subtype.ext (List.cons.inj h).1.symm)
termination_by l => l.length
decreasing_by
  all_goals (rw [List.length_erase_of_mem x.2]; simp)

/-- The count of orders that meet `p`, as a sum over the first element. -/
theorem orders_countP_cons (p : List β → Bool) (a : β) (l : List β) :
    (orders (a :: l)).countP p =
      ((a :: l).attach.map fun x => (orders ((a :: l).erase x.1)).countP (fun σ => p (x.1 :: σ))).sum := by
  rw [orders_cons, List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp, List.countP_map]
  rfl

theorem orders_length : ∀ (l : List β), l.Nodup → (orders l).length = l.length.factorial
  | [], _ => by simp [orders]
  | a :: l, hnd => by
    have h := orders_countP_cons (fun _ => true) a l
    simp only [List.countP_true] at h
    rw [h]
    have : ∀ x ∈ (a :: l).attach,
        (orders ((a :: l).erase x.1)).length = l.length.factorial := by
      intro x _
      rw [orders_length _ (hnd.erase x.1), List.length_erase_of_mem x.2]
      simp
    rw [List.map_congr_left this]
    simp [Nat.factorial_succ]
    ring
termination_by l => l.length
decreasing_by
  rw [List.length_erase_of_mem x.2]
  simp

end orders

/-! ### The walk of the picks over the pool -/

section walk

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- One position of the walk: the entry `e` of the opening is taken out of the entries left; at a
pinned position (`i < k`) the entry that is then `i` places below must be in `T`, and is taken out
too. Returns the entries left, or `none`. -/
def pstepW (k : ℕ) (T : List α) (i : ℕ) (left : List α) (e : α) : Option (List α) :=
  if e ∈ left then
    if i < k then
      match (left.eraseIdx (left.idxOf e))[left.idxOf e + i]? with
      | some c => if c ∈ T then some ((left.eraseIdx (left.idxOf e)).eraseIdx (left.idxOf e + i))
          else none
      | none => none
    else some (left.eraseIdx (left.idxOf e))
  else none

/-- **The walk.** The openings `σ`, in the order of the positions from `i` on, `G` the entry of
each, `left` the entries left: whether every position finds its entry, and every pin an entry of
`T`, each once. -/
def pwalk (k : ℕ) (T : List α) (G : β → α) : ℕ → List α → List β → Bool
  | _, _, [] => true
  | i, left, x :: σ =>
    match pstepW k T i left (G x) with
    | some left' => pwalk k T G (i + 1) left' σ
    | none => false

/-- **The count of arrangements:** the orders of the openings `rem` that the walk takes. -/
def arrangements (k : ℕ) (T : List α) (G : β → α) (i : ℕ) (left : List α) (rem : List β) : ℕ :=
  (orders rem).countP (pwalk k T G i left)

/-- **The admitted prefixes:** the choices, one after the other, of the openings at the pinned
positions from `i` on, with which every pin finds an entry of `T` and, when the pinned positions are
done, every opening still to be placed has its entry left. -/
def prefixes (k : ℕ) (T : List α) (G : β → α) (i : ℕ) (left : List α) : List β → ℕ
  | [] => if k ≤ i then 1 else 0
  | a :: l =>
    if k ≤ i then (if ∀ x ∈ a :: l, G x ∈ left then 1 else 0)
    else ((a :: l).attach.map fun x =>
      match pstepW k T i left (G x.1) with
      | some left' => prefixes k T G (i + 1) left' ((a :: l).erase x.1)
      | none => 0).sum
termination_by l => l.length
decreasing_by
  rw [List.length_erase_of_mem x.2]
  simp

omit [DecidableEq β] in
/-- Past the pins, the walk takes any order whose entries are all left. -/
theorem pwalk_unpinned (k : ℕ) (T : List α) (G : β → α) :
    ∀ (σ : List β) (i : ℕ) (left : List α), k ≤ i → (σ.map G).Nodup →
      (pwalk k T G i left σ = true ↔ ∀ x ∈ σ, G x ∈ left)
  | [], _, _, _, _ => by simp [pwalk]
  | x :: σ, i, left, hki, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hx, hnd⟩ := hnd
    simp only [pwalk, pstepW, show ¬ i < k by omega, if_false, List.mem_cons, forall_eq_or_imp]
    by_cases hxl : G x ∈ left
    · rw [if_pos hxl]
      simp only [hxl, true_and]
      rw [pwalk_unpinned k T G σ (i + 1) _ (by omega) hnd]
      refine forall₂_congr fun y hy => ?_
      have hne : G y ≠ G x := fun h => hx ⟨y, hy, h⟩
      constructor
      · intro h
        exact (List.mem_eraseIdx_iff_getElem?.mp h).elim fun j hj => List.mem_of_getElem? hj.2
      · intro h
        obtain ⟨j, hj⟩ := List.getElem?_of_mem h
        have hjx : j ≠ left.idxOf (G x) := by
          intro hjx
          subst hjx
          rw [List.getElem?_idxOf hxl] at hj
          exact hne (Option.some.inj hj).symm
        exact List.mem_eraseIdx_iff_getElem?.mpr ⟨j, hjx, hj⟩
    · rw [if_neg hxl]
      simp [hxl]

/-- **The count is `(h - k)!` times the number of admitted prefixes.** From position `i`, the
openings `rem` still to be placed, their entries all different, at least as many as pins left:
the orders the walk takes are `(|rem| - (k - i))!` times the admitted prefixes. -/
theorem arrangements_eq (k : ℕ) (T : List α) (G : β → α) :
    ∀ (rem : List β) (i : ℕ) (left : List α), (rem.map G).Nodup → k - i ≤ rem.length →
      arrangements k T G i left rem = (rem.length - (k - i)).factorial * prefixes k T G i left rem
  | [], i, left, _, hk => by
    have : k ≤ i := by simp at hk; omega
    simp [arrangements, orders, pwalk, prefixes, this]
  | a :: l, i, left, hnd, hk => by
    by_cases hki : k ≤ i
    · -- past the pins: every order or none
      unfold arrangements
      rw [prefixes, if_pos hki, show k - i = 0 by omega, Nat.sub_zero]
      have hall : ∀ σ ∈ orders (a :: l), (pwalk k T G i left σ = true ↔ ∀ x ∈ a :: l, G x ∈ left) := by
        intro σ hσ
        have hp := orders_perm _ σ hσ
        rw [pwalk_unpinned k T G σ i left hki ((hp.map G).nodup_iff.mpr hnd)]
        exact ⟨fun h x hx => h x (hp.mem_iff.mpr hx), fun h x hx => h x (hp.mem_iff.mp hx)⟩
      split_ifs with h
      · rw [List.countP_eq_length.mpr (fun σ hσ => (hall σ hσ).mpr h),
          orders_length _ (List.Nodup.of_map G hnd)]
        simp
      · rw [List.countP_eq_zero.mpr (fun σ hσ hp => h ((hall σ hσ).mp hp))]
        simp
    · -- a pinned position: a sum over the opening placed here
      unfold arrangements
      rw [orders_countP_cons, prefixes, if_neg hki, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro x hx
      have hnd' : (((a :: l).erase x.1).map G).Nodup := (hnd.sublist ((List.erase_sublist).map G))
      have hlen : ((a :: l).erase x.1).length = l.length := by
        rw [List.length_erase_of_mem x.2]; simp
      simp only [pwalk]
      cases hs : pstepW k T i left (G x.1) with
      | none => simp
      | some left' =>
        simp only
        have := arrangements_eq k T G ((a :: l).erase x.1) (i + 1) left' hnd' (by rw [hlen]; simp at hk; omega)
        unfold arrangements at this
        rw [this, hlen]
        congr 2
        simp
        omega
termination_by rem => rem.length
decreasing_by
  rw [List.length_erase_of_mem x.2]
  simp

/-- **At least `(h - k)!`** when the walk takes some order. -/
theorem arrangements_ge (k : ℕ) (T : List α) (G : β → α) (rem : List β) (left : List α)
    (hnd : (rem.map G).Nodup) (hk : k ≤ rem.length) (σ : List β) (hσ : σ ∈ orders rem)
    (hw : pwalk k T G 0 left σ = true) :
    (rem.length - k).factorial ≤ arrangements k T G 0 left rem := by
  have heq := arrangements_eq k T G rem 0 left hnd (by omega)
  simp only [Nat.sub_zero] at heq
  have hpos : 0 < arrangements k T G 0 left rem :=
    List.countP_pos_iff.mpr ⟨σ, hσ, hw⟩
  rw [heq] at hpos ⊢
  have : 0 < prefixes k T G 0 left rem := Nat.pos_of_mul_pos_left hpos
  exact Nat.le_mul_of_pos_right _ this

end walk

end Gate
