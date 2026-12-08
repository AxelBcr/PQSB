import Introspection.PQSB.TagsBasic

/-! Facts about the pool rule of the lock with tags (`tagRun`).

    * `takeAt_eq_some`: `takeAt` takes the entry of a rank `d ≥ 0` inside the pool.
    * `tagRun_append`: running the steps of `xs ++ ys` is running those of `xs`, then those of
      `ys` on the pool left.
    * `tagRun_perm`: the entries taken and the pool left rearrange the pool, so no entry is
      taken twice.
    * `tagRun_congr`: the rule reads the numbers only at the positions that its steps read.
    * `tagRun_length`: one entry for each lookup, one for each tag.

    The proofs read a step through the rank it takes from the pool (`TStep.rank`) and the list
    that receives the entry (`TStep.put`): `tagRun_cons`. -/
namespace Introspection.PQSB.Script

/-- `takeAt` takes the entry of rank `d` of the pool, for a rank `r = d` inside it. -/
theorem takeAt_eq_some {α : Type} {pool : List α} {r : ℤ} {x : α} {pool' : List α} :
    takeAt pool r = some (x, pool') ↔
      ∃ d : ℕ, r = d ∧ ∃ hd : d < pool.length, pool[d] = x ∧ pool.eraseIdx d = pool' := by
  unfold takeAt
  constructor
  · intro h
    by_cases hr : r < 0
    · simp [hr] at h
    · rw [ite_eq_right hr] at h
      obtain ⟨y, hy, hxy⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      obtain ⟨hd, hyd⟩ := List.getElem?_eq_some_iff.mp hy
      exact ⟨r.toNat, (Int.toNat_of_nonneg (not_lt.mp hr)).symm, hd, hyd, rfl⟩
  · rintro ⟨d, rfl, hd, rfl, rfl⟩
    have h0 : ¬ ((d : ℤ) < 0) := by omega
    simp [h0, hd]

/-! ## One step of the rule -/

/-- The rank that a step takes from the pool: the join of its numbers or its number, less the
    numbers above the pool. -/
private def TStep.rank (v : ℕ → ℤ) : TStep → ℤ
  | .tag _ qs j a => joinVal j (qs.map v) - a
  | .look p a => v p - a
  | .free p a => v p - a

/-- The results `(lookups, tags, pool)` with the entry `e` that a step took: a lookup's entry
    goes with the lookups', a tag's with the tags'. -/
private def TStep.put {α : Type} :
    TStep → α → List α × List α × List α → List α × List α × List α
  | .tag .., e, x => (x.1, e :: x.2.1, x.2.2)
  | .look .., e, x => (e :: x.1, x.2.1, x.2.2)
  | .free .., e, x => (e :: x.1, x.2.1, x.2.2)

private theorem tagRun_cons {α : Type} (v : ℕ → ℤ) (st : TStep) (sts : List TStep)
    (pool : List α) : tagRun v (st :: sts) pool =
      (takeAt pool (st.rank v)).bind fun r => (tagRun v sts r.2).map (st.put r.1) := by
  cases st <;> rfl

private theorem TStep.put_snd_snd {α : Type} (st : TStep) (e : α)
    (x : List α × List α × List α) : (st.put e x).2.2 = x.2.2 := by
  cases st <;> rfl

private theorem TStep.rank_congr {v v' : ℕ → ℤ} (st : TStep)
    (h : ∀ q ∈ st.reads, v q = v' q) : st.rank v = st.rank v' := by
  cases st with
  | tag g qs j a =>
    have h' : ∀ q ∈ qs, v q = v' q := h
    simp only [TStep.rank, List.map_congr_left h']
  | look p a =>
    have h' : v p = v' p := h p (by simp [TStep.reads])
    simp only [TStep.rank, h']
  | free p a =>
    have h' : v p = v' p := h p (by simp [TStep.reads])
    simp only [TStep.rank, h']

/-! ## The rule over lists of steps -/

/-- Running the steps of `xs ++ ys` is running those of `xs`, then those of `ys` on the pool
    left. -/
theorem tagRun_append {α : Type} (v : ℕ → ℤ) : ∀ (xs ys : List TStep) (pool : List α),
    tagRun v (xs ++ ys) pool = (tagRun v xs pool).bind fun r =>
      (tagRun v ys r.2.2).map fun r' => (r.1 ++ r'.1, r.2.1 ++ r'.2.1, r'.2.2) := by
  intro xs ys
  induction xs with
  | nil =>
    intro pool
    simp [tagRun]
  | cons st xs ih =>
    intro pool
    rw [List.cons_append, tagRun_cons, tagRun_cons]
    cases takeAt pool (st.rank v) with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, ih]
      cases tagRun v xs r.2 with
      | none => rfl
      | some x =>
        simp only [Option.bind_some, Option.map_some, TStep.put_snd_snd]
        cases tagRun v ys x.2.2 with
        | none => rfl
        | some y => cases st <;> simp [TStep.put]

/-- A successful run takes out the entries of the lookups and of the tags, and leaves the
    rest: together a rearrangement of the pool, so no entry is taken twice. -/
theorem tagRun_perm {α : Type} (v : ℕ → ℤ) : ∀ (sts : List TStep) (pool es ts rest : List α),
    tagRun v sts pool = some (es, ts, rest) → (es ++ ts ++ rest).Perm pool := by
  intro sts
  induction sts with
  | nil =>
    intro pool es ts rest h
    simp only [tagRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | cons st sts ih =>
    intro pool es ts rest h
    rw [tagRun_cons] at h
    obtain ⟨⟨x, pool'⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, -, hd, rfl, rfl⟩ := takeAt_eq_some.mp ht
    obtain ⟨⟨es', ts', rest'⟩, hr, hput⟩ := Option.map_eq_some_iff.mp h
    have h1 := ih _ _ _ _ hr
    refine List.Perm.trans ?_ (List.getElem_cons_eraseIdx_perm hd)
    rcases st with ⟨g, qs, j, a⟩ | ⟨p, a⟩ | ⟨p, a⟩
    · simp only [TStep.put, Prod.mk.injEq] at hput
      obtain ⟨rfl, rfl, rfl⟩ := hput
      refine List.Perm.trans ?_ (List.Perm.cons _ h1)
      simp only [List.append_assoc, List.cons_append]
      exact List.perm_middle
    all_goals
      simp only [TStep.put, Prod.mk.injEq] at hput
      obtain ⟨rfl, rfl, rfl⟩ := hput
      simp only [List.cons_append]
      exact List.Perm.cons _ h1

/-- The rule reads the numbers only at the positions that its steps read. -/
theorem tagRun_congr {α : Type} {v v' : ℕ → ℤ} : ∀ (sts : List TStep) (pool : List α),
    (∀ st ∈ sts, ∀ q ∈ st.reads, v q = v' q) → tagRun v sts pool = tagRun v' sts pool := by
  intro sts
  induction sts with
  | nil =>
    intro pool _
    rfl
  | cons st sts ih =>
    intro pool h
    rw [tagRun_cons, tagRun_cons, TStep.rank_congr st (h st (by simp))]
    congr 1
    funext r
    rw [ih r.2 fun s hs => h s (by simp [hs])]

/-- One entry for each lookup, one for each tag. -/
theorem tagRun_length {α : Type} (v : ℕ → ℤ) : ∀ (sts : List TStep) (pool es ts rest : List α),
    tagRun v sts pool = some (es, ts, rest) →
      es.length = sts.countP TStep.isLookup ∧ ts.length = sts.countP fun st => !st.isLookup := by
  intro sts
  induction sts with
  | nil =>
    intro pool es ts rest h
    simp only [tagRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | cons st sts ih =>
    intro pool es ts rest h
    rw [tagRun_cons] at h
    obtain ⟨⟨x, pool'⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨es', ts', rest'⟩, hr, hput⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2⟩ := ih _ _ _ _ hr
    rcases st with ⟨g, qs, j, a⟩ | ⟨p, a⟩ | ⟨p, a⟩ <;>
      simp only [TStep.put, Prod.mk.injEq] at hput <;>
      obtain ⟨rfl, rfl, rfl⟩ := hput <;>
      simp [List.countP_cons, TStep.isLookup, h1, h2]

end Introspection.PQSB.Script
