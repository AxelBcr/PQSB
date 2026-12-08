import Introspection.PQSB.TagsRule
import Introspection.PQSB.ScriptPoolFree

/-! The lookups of the lock with tags: `look p a` is `OP_ROLL <d> OP_PICK OP_HASH160
    OP_EQUALVERIFY` on the number of position `p` on top (a copy of its group); `free p a` is
    `<d0> OP_ROLL` (its number) then the same.

    * `lookStep_exact`, `freeStep_exact`: from `TExact`, the operand is the witness item of position
      `p`'s number (on top, or fetched exactly: its label is left under the pool), a number
      `v = wnum w p`. The variable `OP_ROLL` takes the item at depth `v`: a copy above the pool
      (`v < a`, at most 4 bytes), and the `OP_EQUALVERIFY` with a 20-byte HASH160 fails; the
      pool's entry of rank `v - a`, which the rule takes, and the opening check gives
      `HASH160(Σ_p) = p e` (the pick reaches the label `H p`): `TExact`; or an item under the
      pool: `TDeficit`.
    * `lookStep_deficit`, `freeStep_deficit`: from `TDeficit`, the operand is on top (`look`: an
      item of at most 4 bytes above the pool) or fetched from under the pool (`free`: its depth
      is at least `n` plus the items above the pool, `stepOk`), the variable `OP_ROLL` takes at
      most one commitment, or a copy and the run fails: still `TDeficit`.
    * `roll_pre`, `getElem?_below`, `val_le_four`: an `OP_ROLL` over the items above the pool,
      the pool and the items under it; the item of a label under the pool; the items above the
      pool of an exact state (also used by the tag checks, `TagsTag.lean`). -/
namespace Introspection.PQSB.Script

/-! ## Rolls over the items above the pool, the pool and the items under it -/

/-- An `OP_ROLL` over `pre ++ (pool.map p ++ rest)`: its operand is a number `z ≥ 0`, and it
    takes an item of `pre`, the pool's entry of rank `d = z - pre.length`, or the item `rest[i]`
    for `z = pre.length + pool.length + i`. -/
theorem roll_pre {n : ℕ} {env : Env} {pc : ℕ} {p : Fin n → Bytes} {x : Bytes}
    {pre : Stack} {pool : List (Fin n)} {rest s' : Stack}
    (h : step env pc .roll (x :: (pre ++ (pool.map p ++ rest))) = some s') :
    ∃ z : ℕ, decode x = some (z : ℤ) ∧
      ((∃ y ∈ pre, z < pre.length ∧ s' = y :: (pre.eraseIdx z ++ (pool.map p ++ rest))) ∨
        (∃ (d : ℕ) (hd : d < pool.length), z = pre.length + d ∧
          s' = p pool[d] :: (pre ++ ((pool.eraseIdx d).map p ++ rest))) ∨
        (∃ y i, z = pre.length + pool.length + i ∧ rest[i]? = some y ∧
          s' = y :: (pre ++ (pool.map p ++ rest.eraseIdx i)))) := by
  simp only [step] at h
  obtain ⟨z0, hz, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hneg
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨z, rfl⟩ : ∃ z : ℕ, z0 = z := ⟨z0.toNat, by omega⟩
  simp only [Int.toNat_natCast] at hy ⊢
  refine ⟨z, hz, ?_⟩
  by_cases hz1 : z < pre.length
  · left
    rw [List.getElem?_append_left hz1] at hy
    exact ⟨y, List.mem_of_getElem? hy, hz1, by rw [List.eraseIdx_append_of_lt_length hz1]⟩
  · right
    rw [List.getElem?_append_right (by omega)] at hy
    rw [List.eraseIdx_append_of_length_le (by omega)]
    by_cases hz2 : z - pre.length < pool.length
    · left
      rw [List.getElem?_append_left (by simpa using hz2), List.getElem?_map,
        List.getElem?_eq_getElem hz2, Option.map_some, Option.some.injEq] at hy
      refine ⟨z - pre.length, hz2, by omega, ?_⟩
      rw [← hy, List.eraseIdx_append_of_lt_length (by simpa using hz2), List.eraseIdx_map]
    · right
      have hl : (pool.map p).length ≤ z - pre.length := by simp; omega
      rw [List.getElem?_append_right hl, List.length_map] at hy
      refine ⟨y, z - pre.length - pool.length, by omega, hy, ?_⟩
      rw [List.eraseIdx_append_of_length_le hl, List.length_map]

/-- The item of a label under the pool. -/
theorem getElem?_below {h c : ℕ} {w : Stack} {l : List TLabel} {x : TLabel} (hx : x ∈ l)
    (W : Stack) : (l.map (TLabel.val h c w) ++ W)[l.idxOf x]? = some (TLabel.val h c w x) := by
  have hi := List.idxOf_lt_length_of_mem hx
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, List.getElem_idxOf hi]

/-- The items of labels of at most 4 bytes. -/
theorem val_le_four {h c : ℕ} {w : Stack} {l : List TLabel}
    (hl : ∀ x ∈ l, (TLabel.val h c w x).val.length ≤ 4) :
    ∀ y ∈ l.map (TLabel.val h c w), y.val.length ≤ 4 := by
  simp only [List.mem_map]
  rintro y ⟨x, hx, rfl⟩
  exact hl x hx

/-- The variable `OP_ROLL` of a lookup over `pre ++ (pool.map p ++ rest)`, then `<k> OP_PICK
    OP_HASH160 OP_EQUALVERIFY`, with items of at most 4 bytes in `pre`: an item of `pre` fails
    the comparison with a 20-byte HASH160, so the run takes the pool's entry of rank `d`, the
    operand being `pre.length + d`, whose commitment is HASH160 of the item that the pick
    copies, or an item of `rest`. -/
private theorem look_run {n k : ℕ} {env : Env} {pc : ℕ} {p : Fin n → Bytes} {x : Bytes}
    {pre : Stack} {pool : List (Fin n)} {rest s' : Stack} (hk : k < 256 ^ 3)
    (hpre : ∀ y ∈ pre, y.val.length ≤ 4)
    (h : run env pc [.roll, numOp k, .pick, .hash160, .equalVerify]
      (x :: (pre ++ (pool.map p ++ rest))) = some s') :
    ∃ z : ℕ, decode x = some (z : ℤ) ∧
      ((∃ (d : ℕ) (hd : d < pool.length), z = pre.length + d ∧
          s' = pre ++ ((pool.eraseIdx d).map p ++ rest) ∧
          ∀ i, k = pre.length + pool.length + i →
            ∃ u, rest[i]? = some u ∧ hash160 env.H u = p pool[d]) ∨
        (pre.length + pool.length ≤ z ∧ ∃ rest', s' = pre ++ (pool.map p ++ rest'))) := by
  obtain ⟨s1, h1, h⟩ := run_cons_some h
  obtain ⟨z, hz, ⟨y, hy, -, rfl⟩ | ⟨d, hd, hzd, rfl⟩ | ⟨y, i, hzi, -, rfl⟩⟩ := roll_pre h1
  · -- a copy above the pool: at most 4 bytes against a 20-byte HASH160
    exfalso
    obtain ⟨-, u, -, hu⟩ := run_check hk h
    have h20 : (hash160 env.H u).val.length = 20 :=
      length_read_of_ne (t := .ripemd160) (by decide) _
    have h4 := hpre y hy
    rw [← hu] at h4
    omega
  · obtain ⟨rfl, u, hu, hh⟩ := run_check hk h
    refine ⟨z, hz, Or.inl ⟨d, hd, hzd, rfl, fun i hi => ⟨u, ?_, hh⟩⟩⟩
    have hl : ((pool.eraseIdx d).map p).length = pool.length - 1 := by
      rw [List.length_map, List.length_eraseIdx_of_lt hd]
    rw [hi, show pre.length + pool.length + i = pre.length + (pool.length - 1) + i + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega), hl] at hu
    rwa [show pre.length + (pool.length - 1) + i - pre.length - (pool.length - 1) = i by omega]
      at hu
  · obtain ⟨rfl, -⟩ := run_check hk h
    exact ⟨z, hz, Or.inr ⟨by omega, _, rfl⟩⟩

/-- The deficit after a lookup's variable `OP_ROLL` and check: the pool loses at most one
    commitment. -/
private theorem look_deficit {n k : ℕ} {env : Env} {pc : ℕ} {p : Fin n → Bytes} {x : Bytes}
    {pre : Stack} {pool : List (Fin n)} {rest s' : Stack} (hk : k < 256 ^ 3)
    (hpre : ∀ y ∈ pre, y.val.length ≤ 4)
    (h : run env pc [.roll, numOp k, .pick, .hash160, .equalVerify]
      (x :: (pre ++ (pool.map p ++ rest))) = some s') :
    ∃ (pool' : List (Fin n)) (rest' : Stack), pool'.length ≤ pool.length ∧
      pool.length ≤ pool'.length + 1 ∧ s' = pre ++ pool'.map p ++ rest' := by
  obtain ⟨z, -, ⟨d, hd, -, rfl, -⟩ | ⟨-, rest', rfl⟩⟩ := look_run hk hpre h
  · have := List.length_eraseIdx_of_lt hd
    exact ⟨_, _, by omega, by omega, (List.append_assoc _ _ _).symm⟩
  · exact ⟨pool, rest', le_rfl, by omega, (List.append_assoc _ _ _).symm⟩

/-- The rule after one more lookup of position `q`, whose number `z = a + d` takes the entry of
    rank `d`. -/
private theorem tagRun_snoc_look {n : ℕ} {w : Stack} {done : List TStep}
    {es ts pool : List (Fin n)}
    (hrule : tagRun (wnum w) done (List.finRange n) = some (es, ts, pool)) {q a z d : ℕ}
    (hz : decode (w.getD (5 * q) empty) = some (z : ℤ)) (hd : d < pool.length)
    (hzd : z = a + d) (st : TStep) (hst : st = .look q a ∨ st = .free q a) :
    tagRun (wnum w) (done ++ [st]) (List.finRange n) =
      some (es ++ [pool[d]], ts, pool.eraseIdx d) := by
  have hv : wnum w q - (a : ℤ) = (d : ℤ) := by
    simp only [wnum, hz, Option.getD_some]
    omega
  have ht : takeAt pool (d : ℤ) = some (pool[d], pool.eraseIdx d) := by
    simp [takeAt, List.getElem?_eq_getElem hd]
  rw [tagRun_append, hrule, Option.bind_some]
  rcases hst with rfl | rfl <;> simp [tagRun, hv, ht]

/-- The openings checked after one more lookup, position `es.length`, of entry `e`. -/
private theorem hash_snoc {n h c : ℕ} {H : Point → Answer} {p : Fin n → Bytes} {w : Stack}
    {es : List (Fin n)} (hop : ∀ i (hi : i < es.length),
      hash160 H (TLabel.val h c w (.H i)) = p es[i]) {e : Fin n}
    (he : hash160 H (TLabel.val h c w (.H es.length)) = p e) :
    ∀ i (hi : i < (es ++ [e]).length), hash160 H (TLabel.val h c w (.H i)) = p (es ++ [e])[i] := by
  intro i hi
  rcases Nat.lt_or_ge i es.length with hlt | hge
  · rw [List.getElem_append_left hlt]
    exact hop i hlt
  · obtain rfl : i = es.length := by simp at hi; omega
    simpa using he

/-! ## The lookups -/

/-- A lookup whose number is on top, from an exact state. -/
theorem lookStep_exact {n h c : ℕ} (env : Env) (p : Fin n → Bytes) (w : Stack) {σ : TState}
    {q a : ℕ} (hok : stepOk σ (.look q a) = true)
    (hD : n + σ.above.length + σ.below.length + 2 < 256 ^ 3) {done : List TStep} {pc : ℕ}
    {s s' : Stack} (hx : TExact env.H p h c w done σ s)
    (hrun : run env pc (stepOps n σ (.look q a)) s = some s') :
    TExact env.H p h c w (done ++ [.look q a]) (σ.next (.look q a)) s' ∨
      TDeficit p (σ.next (.look q a)) s' := by
  obtain ⟨above, pos, grp, below⟩ := σ
  obtain ⟨es, ts, pool, hrule, hes, hts, hpool, habove, rfl, hop, htag⟩ := hx
  simp only [stepOk, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hok
  obtain ⟨⟨⟨hq, hhead⟩, ha⟩, hH⟩ := hok
  obtain ⟨tl, rfl⟩ := List.head?_eq_some_iff.mp hhead
  dsimp only [TState.taken] at hes hts hpool habove hD
  simp only [List.length_cons] at hD ha
  have hml : (tl.map (TLabel.val h c w)).length = tl.length := by simp
  have hi := List.idxOf_le_length (l := below) (a := .H q)
  simp only [stepOps, TState.taken, List.length_cons, List.map_cons, List.cons_append,
    List.append_assoc] at hrun
  have hpre := val_le_four (l := tl) (fun x hx => habove x (List.mem_cons_of_mem _ hx))
  obtain ⟨z, hz, ⟨d, hd, hzd, rfl, hck⟩ | ⟨hle, rest', rfl⟩⟩ := look_run (by omega) hpre hrun
  · -- the entry of rank `d`: the opening of position `q` checked
    left
    obtain ⟨u, hu, hh⟩ := hck (below.idxOf (.H q)) (by omega)
    rw [getElem?_below hH, Option.some.injEq] at hu
    subst hu
    refine ⟨es ++ [pool[d]], ts, pool.eraseIdx d,
      tagRun_snoc_look hrule hz hd (by omega) (.look q a) (Or.inl rfl),
      by simp [hes, TState.next], hts, ?_, fun x hx => habove x (List.mem_cons_of_mem _ hx),
      by simp [TState.next], hash_snoc hop (by rw [hes, ← hq]; exact hh), htag⟩
    simp only [TState.next, TState.taken, List.length_eraseIdx_of_lt hd]
    omega
  · -- an item under the pool: one commitment more than the layout leaves
    right
    exact ⟨tl.map (TLabel.val h c w), pool, rest', by simp [TState.next], hpre, by omega,
      by simp only [TState.next, TState.taken]; omega, by simp⟩

/-- A lookup whose number is on top, from a deficit. -/
theorem lookStep_deficit {n : ℕ} (env : Env) (p : Fin n → Bytes) {σ : TState} {q a : ℕ}
    (hok : stepOk σ (.look q a) = true)
    (hD : n + σ.above.length + σ.below.length + 2 < 256 ^ 3) {pc : ℕ} {s s' : Stack}
    (hx : TDeficit p σ s) (hrun : run env pc (stepOps n σ (.look q a)) s = some s') :
    TDeficit p (σ.next (.look q a)) s' := by
  obtain ⟨above, pos, grp, below⟩ := σ
  obtain ⟨A, pool, rest, hA, hA4, hpn, hlt, rfl⟩ := hx
  simp only [stepOk, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hok
  obtain ⟨⟨⟨-, hhead⟩, -⟩, -⟩ := hok
  obtain ⟨tl, rfl⟩ := List.head?_eq_some_iff.mp hhead
  dsimp only [TState.taken] at hA hlt hD
  obtain ⟨x, A', rfl⟩ : ∃ x A', A = x :: A' := by
    cases A with
    | nil => simp at hA
    | cons x A' => exact ⟨x, A', rfl⟩
  simp only [List.length_cons] at hD hA
  have hi := List.idxOf_le_length (l := below) (a := .H q)
  simp only [stepOps, TState.taken, List.length_cons, List.cons_append, List.append_assoc] at hrun
  obtain ⟨pool', rest', h1, h2, rfl⟩ :=
    look_deficit (by omega) (fun y hy => hA4 y (List.mem_cons_of_mem _ hy)) hrun
  exact ⟨A', pool', rest', by simp only [TState.next, List.tail_cons]; omega,
    fun y hy => hA4 y (List.mem_cons_of_mem _ hy), by omega,
    by simp only [TState.next, TState.taken]; omega, rfl⟩

/-- A lookup that fetches its number, from an exact state. -/
theorem freeStep_exact {n h c : ℕ} (env : Env) (p : Fin n → Bytes) (w : Stack) {σ : TState}
    {q a : ℕ} (hok : stepOk σ (.free q a) = true)
    (hD : n + σ.above.length + σ.below.length + 2 < 256 ^ 3) {done : List TStep} {pc : ℕ}
    {s s' : Stack} (hx : TExact env.H p h c w done σ s)
    (hrun : run env pc (stepOps n σ (.free q a)) s = some s') :
    TExact env.H p h c w (done ++ [.free q a]) (σ.next (.free q a)) s' ∨
      TDeficit p (σ.next (.free q a)) s' := by
  obtain ⟨above, pos, grp, below⟩ := σ
  obtain ⟨es, ts, pool, hrule, hes, hts, hpool, habove, rfl, hop, htag⟩ := hx
  simp only [stepOk, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, TState.taken] at hok
  obtain ⟨⟨⟨⟨hq, hidx⟩, -⟩, ha⟩, hH⟩ := hok
  dsimp only [TState.taken] at hes hts hpool habove hD
  have hml : (above.map (TLabel.val h c w)).length = above.length := by simp
  have hi0 := List.idxOf_lt_length_of_mem hidx
  have hi1 := List.idxOf_le_length (l := below.erase (.idx q)) (a := .H q)
  have hel := List.length_erase_le (a := TLabel.idx q) (l := below)
  simp only [stepOps, TState.taken, List.append_assoc] at hrun
  -- `<d0> OP_ROLL`: the number of position `q`, left under the pool
  have hrun := run_numOp_some hrun
  obtain ⟨s1, e1, hrun⟩ := run_cons_some hrun
  obtain ⟨z0, hz0, ⟨-, -, hz1, -⟩ | ⟨d0, hd0, hz1, -⟩ | ⟨y, i0, hz1, hy, rfl⟩⟩ := roll_pre e1 <;>
    rw [decode_encode_nat (by omega), Option.some.injEq, Nat.cast_inj] at hz0 <;> subst hz0
  · omega
  · omega
  obtain rfl : i0 = below.idxOf (.idx q) := by omega
  rw [getElem?_below hidx, Option.some.injEq] at hy
  subst hy
  have hrest : (below.map (TLabel.val h c w) ++ w.drop (5 * h + c)).eraseIdx
      (below.idxOf (.idx q)) = (below.erase (.idx q)).map (TLabel.val h c w) ++
        w.drop (5 * h + c) := by
    rw [List.eraseIdx_append_of_lt_length (by simpa using hi0), List.eraseIdx_map,
      ← List.erase_eq_eraseIdx_of_idxOf rfl]
  rw [hrest] at hrun
  -- the variable `OP_ROLL`, then the opening check
  have hpre := val_le_four habove
  obtain ⟨z, hz, ⟨d, hd, hzd, rfl, hck⟩ | ⟨hle, rest', rfl⟩⟩ := look_run (by omega) hpre hrun
  · left
    obtain ⟨u, hu, hh⟩ := hck ((below.erase (.idx q)).idxOf (.H q)) (by omega)
    rw [getElem?_below hH, Option.some.injEq] at hu
    subst hu
    refine ⟨es ++ [pool[d]], ts, pool.eraseIdx d,
      tagRun_snoc_look hrule hz hd (by omega) (.free q a) (Or.inr rfl),
      by simp [hes, TState.next], hts, ?_, habove, by simp [TState.next],
      hash_snoc hop (by rw [hes, ← hq]; exact hh), htag⟩
    simp only [TState.next, TState.taken, List.length_eraseIdx_of_lt hd]
    omega
  · right
    exact ⟨above.map (TLabel.val h c w), pool, rest', by simp [TState.next], hpre, by omega,
      by simp only [TState.next, TState.taken]; omega, by simp⟩

/-- A lookup that fetches its number, from a deficit. -/
theorem freeStep_deficit {n : ℕ} (env : Env) (p : Fin n → Bytes) {σ : TState} {q a : ℕ}
    (hok : stepOk σ (.free q a) = true)
    (hD : n + σ.above.length + σ.below.length + 2 < 256 ^ 3) {pc : ℕ} {s s' : Stack}
    (hx : TDeficit p σ s) (hrun : run env pc (stepOps n σ (.free q a)) s = some s') :
    TDeficit p (σ.next (.free q a)) s' := by
  obtain ⟨above, pos, grp, below⟩ := σ
  obtain ⟨A, pool, rest, hA, hA4, hpn, hlt, rfl⟩ := hx
  simp only [stepOk, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, TState.taken] at hok
  obtain ⟨⟨⟨⟨-, -⟩, htk⟩, -⟩, -⟩ := hok
  replace htk := of_decide_eq_true htk
  dsimp only [TState.taken] at hA hlt hD
  have hi0 := List.idxOf_le_length (l := below) (a := .idx q)
  have hi1 := List.idxOf_le_length (l := below.erase (.idx q)) (a := .H q)
  have hel := List.length_erase_le (a := TLabel.idx q) (l := below)
  simp only [stepOps, TState.taken, List.append_assoc] at hrun
  -- `<d0> OP_ROLL` reaches under the pool: its depth is at least `n` plus the items above it
  have hrun := run_numOp_some hrun
  obtain ⟨s1, e1, hrun⟩ := run_cons_some hrun
  obtain ⟨z0, hz0, ⟨-, -, hz1, -⟩ | ⟨d0, hd0, hz1, -⟩ | ⟨y, i0, -, -, rfl⟩⟩ := roll_pre e1 <;>
    rw [decode_encode_nat (by omega), Option.some.injEq, Nat.cast_inj] at hz0 <;> subst hz0
  · omega
  · omega
  -- the variable `OP_ROLL` takes at most one commitment
  obtain ⟨pool', rest', h1, h2, rfl⟩ := look_deficit (by omega) hA4 hrun
  exact ⟨A, pool', rest', hA, hA4, by omega, by simp only [TState.next, TState.taken]; omega, rfl⟩

end Introspection.PQSB.Script
