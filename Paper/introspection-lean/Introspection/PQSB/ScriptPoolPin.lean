import Introspection.PQSB.ScriptPoolBasic

/-! A pinned position (`j < c`) of `segwitLock` (`segwitPos`, `p2wsh_pins.script_of` for
    `i < k`; paper, Appendix `app:script`, "Pins"):
    `<n + 2j> OP_PICK OP_ROLL <n + 2j + 2> OP_PICK OP_HASH160 OP_EQUALVERIFY`
    `<n + 2j - 1> OP_ROLL [<j> OP_ADD] OP_ROLL <n + 2j + 3> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY`,
    without the addition at `j = 0`.

    The fixed depths reach below the pool, with one exception (paper, same paragraph): at
    `j = 0` the index fetch `<n - 1> OP_ROLL` reaches the last commitment if the first
    variable `OP_ROLL` took a witness item, so that all `n` commitments are left; the next
    `OP_ROLL` then reads a commitment as a number, and a commitment has more than 4 bytes.

    * `pin_exact`: from `Exact` before position `j`, the index is `w[grp c j]`, the opening
      `w[grp c j + 2]` and the tag `w[grp c j + 5]`. If both variable `OP_ROLL`s take
      commitments, the first the entry `e` of rank `d` and the second the entry `t` of rank
      `d + j` of the pool without `e`, the checks give `HASH160(opening) = p e` and
      `RIPEMD160(tag) = p t`, the pool rule takes `e` with pin `t` (`poolRun_snoc_pin`), and
      the state is `Exact` before position `j + 1`. If either took a witness item, more than
      `n - used c (j + 1)` commitments are left: `Deficit` (at `j = 0`, a miss of the first
      makes the run fail, as above).
    * `pin_deficit`: from `Deficit`, which needs `j ≥ 1`, the pool loses at most two
      commitments, as many as the layout takes: still `Deficit`. -/
namespace Introspection.PQSB.Script

/-! ## Steps of a pinned position -/

/-- The six items of a group, top first. -/
private theorem drop_six {w : Stack} {k : ℕ} (h : k + 6 ≤ w.length) :
    w.drop k = w.getD k empty :: w.getD (k + 1) empty :: w.getD (k + 2) empty ::
      w.getD (k + 3) empty :: w.getD (k + 4) empty :: w.getD (k + 5) empty :: w.drop (k + 6) := by
  rw [drop_eq_getD_cons (show k < w.length by omega),
    drop_eq_getD_cons (show k + 1 < w.length by omega),
    drop_eq_getD_cons (show k + 1 + 1 < w.length by omega),
    drop_eq_getD_cons (show k + 1 + 1 + 1 < w.length by omega),
    drop_eq_getD_cons (show k + 1 + 1 + 1 + 1 < w.length by omega),
    drop_eq_getD_cons (show k + 1 + 1 + 1 + 1 + 1 < w.length by omega)]

/-- A fixed-depth `OP_PICK` that reaches item `i` of `rest` under `pre`. -/
private theorem pick_at {env : Env} {pc k : ℕ} {s s' : Stack}
    (h : step env pc .pick (encode k :: s) = some s') (hk : k < 256 ^ 3) {pre rest : Stack}
    (hs : s = pre ++ rest) (i : ℕ) (hi : k = pre.length + i) :
    ∃ z, rest[i]? = some z ∧ s' = z :: s := by
  subst hs hi
  rw [step_pick_numOp hk, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨z, hz, rfl⟩

/-- A fixed-depth `OP_ROLL` that reaches item `i` of `rest` under `pre`. -/
private theorem roll_at {env : Env} {pc k : ℕ} {s s' : Stack}
    (h : step env pc .roll (encode k :: s) = some s') (hk : k < 256 ^ 3) {pre rest : Stack}
    (hs : s = pre ++ rest) (i : ℕ) (hi : k = pre.length + i) :
    ∃ z, rest[i]? = some z ∧ s' = z :: (pre ++ rest.eraseIdx i) := by
  subst hs hi
  rw [step_roll_numOp hk, List.getElem?_append_right (by omega),
    List.eraseIdx_append_of_length_le (by omega), Nat.add_sub_cancel_left] at h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨z, hz, rfl⟩

/-- An `OP_PICK` that does not fail pushes an item. -/
private theorem step_pick_cons {env : Env} {pc : ℕ} {x : Bytes} {s s' : Stack}
    (h : step env pc .pick (x :: s) = some s') : ∃ z, s' = z :: s := by
  simp only [step] at h
  obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h
  obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨z, rfl⟩

/-- A variable `OP_ROLL` over the pool takes at most one commitment. -/
private theorem roll_pool {n : ℕ} {env : Env} {pc : ℕ} {p : Fin n → Bytes} {x : Bytes}
    {pool : List (Fin n)} {rest s' : Stack}
    (h : step env pc .roll (x :: (pool.map p ++ rest)) = some s') :
    ∃ (y : Bytes) (pool' : List (Fin n)) (rest' : Stack), pool'.length ≤ pool.length ∧
      pool.length ≤ pool'.length + 1 ∧ s' = y :: (pool'.map p ++ rest') := by
  obtain ⟨d, -, ⟨hd, rfl⟩ | ⟨y, -, -, rfl⟩⟩ := step_roll_pool h
  · have := List.length_eraseIdx_of_lt hd
    exact ⟨_, _, _, by omega, by omega, rfl⟩
  · exact ⟨y, pool, _, le_rfl, by omega, rfl⟩

/-- `<j> OP_ADD` of a pinned position, none at `j = 0`: the item on top becomes `v`, the
    index plus `j` if the item was the index. -/
private theorem run_addOps {env : Env} {pc j : ℕ} (hj : j < 256 ^ 3) {x : Bytes}
    {s s' : Stack} {tail : List Op}
    (h : run env pc ((if j = 0 then [] else [numOp j, .add]) ++ tail) (x :: s) = some s') :
    ∃ pc' v, (j = 0 → v = x) ∧
      (∀ d : ℕ, decode x = some (d : ℤ) → d + j < 256 ^ 3 →
        decode v = some ((d + j : ℕ) : ℤ)) ∧ run env pc' tail (v :: s) = some s' := by
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, List.nil_append] at h
    exact ⟨pc, x, fun _ => rfl, fun d hd _ => hd, h⟩
  · simp only [hj0, ↓reduceIte, List.cons_append, List.nil_append] at h
    have h := run_numOp_some h
    obtain ⟨s1, e1, h⟩ := run_cons_some h
    simp only [step] at e1
    obtain ⟨a, ha, e1⟩ := Option.bind_eq_some_iff.mp e1
    obtain ⟨b, hb, e1⟩ := Option.bind_eq_some_iff.mp e1
    rw [decode_encode_nat hj, Option.some.injEq] at hb
    subst hb
    obtain rfl := Option.some.inj e1
    refine ⟨_, _, fun h0 => absurd h0 hj0, fun d hd hdj => ?_, h⟩
    rw [hd, Option.some.injEq] at ha
    rw [← ha, ← Nat.cast_add]
    exact decode_encode_nat hdj

/-- `<k> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY` reaching below the pool, under one item. -/
private theorem pin_tail_deficit {n k : ℕ} {env : Env} {p : Fin n → Bytes} {pc : ℕ}
    (hk : k < 256 ^ 3) {y : Bytes} {pool : List (Fin n)} {rest s' : Stack}
    (hl : pool.length + 1 ≤ k)
    (h : run env pc [numOp k, .roll, .ripemd160, .equalVerify] (y :: (pool.map p ++ rest)) =
      some s') :
    ∃ rest', s' = pool.map p ++ rest' := by
  have h := run_numOp_some h
  obtain ⟨s1, e1, h⟩ := run_cons_some h
  obtain ⟨z, -, rfl⟩ := roll_at e1 hk (pre := y :: pool.map p) rfl (k - pool.length - 1)
    (by simp only [List.length_cons, List.length_map]; omega)
  have h := run_step_eq rfl h
  obtain ⟨s2, e2, h⟩ := run_cons_some h
  obtain ⟨a, e2⟩ := step_equalVerify_some e2
  simp only [List.cons_append, List.cons.injEq] at e2
  obtain ⟨-, -, rfl⟩ := e2
  exact ⟨_, (Option.some.inj h).symm⟩

/-- A pinned position after its first variable `OP_ROLL`, with the pool under one item and the
    index fetch reaching below the pool: the pool loses at most one more commitment. -/
private theorem pin_rest_deficit {n j : ℕ} {env : Env} {p : Fin n → Bytes} {pc : ℕ}
    (hD : n + 2 * j + 3 < 256 ^ 3) {y : Bytes} {pool : List (Fin n)} {rest s' : Stack}
    (hl : pool.length ≤ n + 2 * j - 1)
    (h : run env pc (numOp (n + 2 * j + 2) :: .pick :: .hash160 :: .equalVerify ::
      numOp (n + 2 * j - 1) :: .roll :: ((if j = 0 then [] else [numOp j, .add]) ++
        [.roll, numOp (n + 2 * j + 3), .roll, .ripemd160, .equalVerify]))
      (y :: (pool.map p ++ rest)) = some s') :
    ∃ (pool' : List (Fin n)) (rest' : Stack), pool'.length ≤ pool.length ∧
      pool.length ≤ pool'.length + 1 ∧ s' = pool'.map p ++ rest' := by
  have h := run_numOp_some h
  obtain ⟨s1, e1, h⟩ := run_cons_some h
  obtain ⟨z, rfl⟩ := step_pick_cons e1
  have h := run_step_eq rfl h
  obtain ⟨s2, e2, h⟩ := run_cons_some h
  obtain ⟨a, e2⟩ := step_equalVerify_some e2
  simp only [List.cons.injEq] at e2
  obtain ⟨-, -, rfl⟩ := e2
  have h := run_numOp_some h
  obtain ⟨s3, e3, h⟩ := run_cons_some h
  obtain ⟨u, -, rfl⟩ := roll_at e3 (by omega) (pre := pool.map p) rfl
    (n + 2 * j - 1 - pool.length) (by simp only [List.length_map]; omega)
  obtain ⟨pc', v, -, -, h⟩ := run_addOps (by omega) h
  obtain ⟨s4, e4, h⟩ := run_cons_some h
  obtain ⟨y', pool', rest', h1, h2, rfl⟩ := roll_pool e4
  obtain ⟨rest'', rfl⟩ := pin_tail_deficit (by omega) (by omega) h
  exact ⟨pool', rest'', h1, h2, rfl⟩

-- SLICE P1
/-- A pinned position from the exact state: exact again, or a deficit. Needs the six items of
    the group of position `j` (`hw`), depths that decode (`hD`) and commitments of more than 4
    bytes (`hp`, for the exception at `j = 0`); nothing about the signature checks.

    Proof plan: `Exact` gives `s = pool.map p ++ kept w c j ++ w.drop (grp c j)` with
    `pool.length = n - 2j`, `(kept w c j).length = 4j`, `grp c j = 6j`. Follow the opcodes with
    `run_cons_some`, `step_pick_numOp`, `step_roll_numOp`, `step_roll_pool` (twice),
    `decode_encode` for the result of `OP_ADD`, as in `segwit_opening`. -/
theorem pin_exact {n c j : ℕ} (env : Env) (p : Fin n → Bytes) (hp : ∀ e, 4 < (p e).val.length)
    (w : Stack) (hjc : j < c) (hw : grp c j + 6 ≤ w.length) (hD : n + 2 * j + 3 < 256 ^ 3)
    {pc : ℕ} {s s' : Stack} (hs : Exact env.H p c w j s)
    (hrun : run env pc (segwitPos n c j) s = some s') :
    Exact env.H p c w (j + 1) s' ∨ Deficit p c (j + 1) s' := by
  obtain ⟨es, ts, pool, hes, hts, hnd, hlen, hpr, rfl, ho⟩ := hs
  have hmin : min j c = j := by omega
  have hP : pool.length + 2 * j = n := by simp only [used, hmin] at hlen; omega
  have hK := length_kept w c j
  have hg1 : grp c (j + 1) = grp c j + 6 := by simp only [grp]; omega
  have hu1 : used c (j + 1) = 2 * j + 2 := by simp only [used]; omega
  rw [segwitPos, drop_six hw] at hrun
  simp only [hjc, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc] at hrun
  -- `<n + 2j> OP_PICK`: a copy of the index
  have hrun := run_numOp_some hrun
  obtain ⟨s1, e1, hrun⟩ := run_cons_some hrun
  obtain ⟨z, hz, rfl⟩ := pick_at e1 (by omega) (pre := pool.map p ++ kept w c j)
    (List.append_assoc _ _ _).symm 0 (by simp only [List.length_append, List.length_map]; omega)
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hz
  subst hz
  -- the first variable `OP_ROLL`
  obtain ⟨s2, e2, hrun⟩ := run_cons_some hrun
  obtain ⟨d, hdx, ⟨hd, rfl⟩ | ⟨y, hdP, -, rfl⟩⟩ := step_roll_pool e2
  · -- it took the entry `pool[d]`: `<n + 2j + 2> OP_PICK OP_HASH160 OP_EQUALVERIFY` on the opening
    have hl1 : (pool.eraseIdx d).length = pool.length - 1 := List.length_eraseIdx_of_lt hd
    have hrun := run_numOp_some hrun
    obtain ⟨s3, e3, hrun⟩ := run_cons_some hrun
    obtain ⟨z, hz, rfl⟩ := pick_at e3 (by omega)
      (pre := p pool[d] :: ((pool.eraseIdx d).map p ++ kept w c j))
      (congrArg (List.cons _) (List.append_assoc _ _ _).symm) 2
      (by simp only [List.length_cons, List.length_append, List.length_map]; omega)
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hz
    subst hz
    have hrun := run_step_eq rfl hrun
    obtain ⟨s4, e4, hrun⟩ := run_cons_some hrun
    obtain ⟨a, e4⟩ := step_equalVerify_some e4
    simp only [List.cons.injEq] at e4
    obtain ⟨rfl, hh, rfl⟩ := e4
    -- `<n + 2j - 1> OP_ROLL`: the index again
    have hrun := run_numOp_some hrun
    obtain ⟨s5, e5, hrun⟩ := run_cons_some hrun
    obtain ⟨z, hz, rfl⟩ := roll_at e5 (by omega) (pre := (pool.eraseIdx d).map p ++ kept w c j)
      (List.append_assoc _ _ _).symm 0
      (by simp only [List.length_append, List.length_map]; omega)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hz
    subst hz
    simp only [List.eraseIdx_cons_zero, List.append_assoc] at hrun
    -- `[<j> OP_ADD]`: the rank `d + j`, then the second variable `OP_ROLL`
    obtain ⟨pc', v, -, hv, hrun⟩ := run_addOps (by omega) hrun
    have hv := hv d hdx (by omega)
    obtain ⟨s6, e6, hrun⟩ := run_cons_some hrun
    obtain ⟨d', hdv, ⟨hd', rfl⟩ | ⟨y, hdP', -, rfl⟩⟩ := step_roll_pool e6
    · -- it took the pin's entry: `<n + 2j + 3> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY` on the tag
      rw [hv, Option.some.injEq, Nat.cast_inj] at hdv
      subst hdv
      have hl2 : ((pool.eraseIdx d).eraseIdx (d + j)).length = pool.length - 2 := by
        rw [List.length_eraseIdx_of_lt hd', hl1]; omega
      have hrun := run_numOp_some hrun
      obtain ⟨s7, e7, hrun⟩ := run_cons_some hrun
      obtain ⟨z, hz, rfl⟩ := roll_at e7 (by omega)
        (pre := p (pool.eraseIdx d)[d + j] ::
          (((pool.eraseIdx d).eraseIdx (d + j)).map p ++ kept w c j))
        (congrArg (List.cons _) (List.append_assoc _ _ _).symm) 4
        (by simp only [List.length_cons, List.length_append, List.length_map]; omega)
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hz
      subst hz
      have hrun := run_step_eq rfl hrun
      obtain ⟨s8, e8, hrun⟩ := run_cons_some hrun
      obtain ⟨a, e8⟩ := step_equalVerify_some e8
      simp only [List.cons_append, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero,
        List.cons.injEq] at e8
      obtain ⟨rfl, ht, rfl⟩ := e8
      obtain rfl := Option.some.inj hrun
      left
      have hpin := poolRun_snoc_pin hpr (by omega) hnd hd (t := (pool.eraseIdx d)[d + j])
        (by rw [hes]; exact List.getElem?_eq_getElem hd')
      rw [hes] at hpin
      refine ⟨es ++ [pool[d]], ts ++ [(pool.eraseIdx d)[d + j]],
        (pool.eraseIdx d).eraseIdx (d + j), by simp [hes], by simp [hts]; omega,
        List.Nodup.eraseIdx _ (List.Nodup.eraseIdx _ hnd), by omega, hpin, ?_, ?_⟩
      · rw [kept_succ, hg1]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      · refine Opened.tag (Opened.snoc ho (d := d) ?_ ?_ ?_) ?_
        · rw [hes]; exact hdx
        · rw [poolAfter_eq hpr]; exact List.getElem?_eq_getElem hd
        · rw [hes]; exact hh.symm
        · rw [hts, hmin]; exact ht.symm
    · -- it took a witness item: one commitment more than the layout leaves
      right
      obtain ⟨rest', rfl⟩ := pin_tail_deficit (by omega) (by omega) hrun
      exact ⟨pool.eraseIdx d, rest', by omega, by omega, rfl⟩
  · -- it took a witness item: the pool keeps its `n - 2j` commitments
    by_cases hlj : pool.length ≤ n + 2 * j - 1
    · right
      obtain ⟨pool', rest', h1, h2, rfl⟩ := pin_rest_deficit hD hlj hrun
      exact ⟨pool', rest', by omega, by omega, rfl⟩
    · -- `j = 0`: the index fetch `<n - 1> OP_ROLL` takes the last commitment, no number
      exfalso
      obtain rfl : j = 0 := by omega
      have hrun := run_numOp_some hrun
      obtain ⟨s3, e3, hrun⟩ := run_cons_some hrun
      obtain ⟨z, rfl⟩ := step_pick_cons e3
      have hrun := run_step_eq rfl hrun
      obtain ⟨s4, e4, hrun⟩ := run_cons_some hrun
      obtain ⟨a, e4⟩ := step_equalVerify_some e4
      simp only [List.cons.injEq] at e4
      obtain ⟨-, -, rfl⟩ := e4
      have hrun := run_numOp_some hrun
      obtain ⟨s5, e5, hrun⟩ := run_cons_some hrun
      obtain ⟨d5, hd5, ⟨hd5', rfl⟩ | ⟨-, hd5', -, -⟩⟩ := step_roll_pool e5
      · obtain ⟨pc', v, hv, -, hrun⟩ := run_addOps (by omega) hrun
        obtain rfl := hv rfl
        obtain ⟨s6, e6, -⟩ := run_cons_some hrun
        have hnum := decode_of_four_lt (hp pool[d5])
        simp [step, hnum] at e6
      · rw [decode_encode_nat (by omega), Option.some.injEq] at hd5
        omega

-- SLICE P2
/-- A pinned position from a deficit: still a deficit. `Deficit` before `j` forces `j ≥ 1`
    (the pool has at most `n` commitments), so every fixed depth reaches below the pool, and
    the two variable `OP_ROLL`s take at most two commitments. -/
theorem pin_deficit {n c j : ℕ} (env : Env) (p : Fin n → Bytes) (hjc : j < c)
    (hD : n + 2 * j + 3 < 256 ^ 3) {pc : ℕ} {s s' : Stack} (hs : Deficit p c j s)
    (hrun : run env pc (segwitPos n c j) s = some s') : Deficit p c (j + 1) s' := by
  obtain ⟨pool, rest, hle, hlt, rfl⟩ := hs
  have hu : used c j = 2 * j := by simp only [used]; omega
  have hu1 : used c (j + 1) = 2 * j + 2 := by simp only [used]; omega
  rw [segwitPos] at hrun
  simp only [hjc, ↓reduceIte, List.cons_append, List.nil_append] at hrun
  -- `<n + 2j> OP_PICK OP_ROLL`: the pool loses at most one commitment
  have hrun := run_numOp_some hrun
  obtain ⟨s1, e1, hrun⟩ := run_cons_some hrun
  obtain ⟨z, rfl⟩ := step_pick_cons e1
  obtain ⟨s2, e2, hrun⟩ := run_cons_some hrun
  obtain ⟨y, pool1, rest1, h1a, h1b, rfl⟩ := roll_pool e2
  -- the rest, `j ≥ 1`: at most one more
  obtain ⟨pool2, rest2, h2a, h2b, rfl⟩ := pin_rest_deficit hD (by omega) hrun
  exact ⟨pool2, rest2, by omega, by omega, rfl⟩

end Introspection.PQSB.Script
