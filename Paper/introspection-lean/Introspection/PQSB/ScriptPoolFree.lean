import Introspection.PQSB.ScriptPoolBasic

/-! A position without a pin (`c ≤ j`) of `segwitLock`:
    `<n + 3j - c> OP_ROLL OP_ROLL <n + 3j - c + 1> OP_PICK OP_HASH160 OP_EQUALVERIFY`
    (`segwitPos`, `p2wsh_pins.script_of` for `i >= k`, `p2wsh.script_of` lines 188-190).

    Both fixed depths reach below the pool: the pool has at most `n` commitments, and there is
    nothing above it when the index is fetched and only the item that the variable `OP_ROLL`
    took when the opening is copied. So only the variable `OP_ROLL` can take a commitment.

    * `free_exact`: from `Exact` before position `j`, the index is the first item of the group
      of position `j` (`w[grp c j]`) and the opening its third. If the variable `OP_ROLL` takes
      the pool's entry of rank `d`, the opening check gives `HASH160(w[grp c j + 2]) = p e` for
      that entry `e`, the pool rule takes `e` (`poolRun_snoc_free`), and the state is `Exact`
      before position `j + 1`. Otherwise it took a witness item, the pool keeps its
      `n - used c j` commitments, one more than the layout leaves after position `j`:
      `Deficit`.
    * `free_deficit`: from `Deficit`, the pool loses at most one commitment, as many as the
      layout takes, so the state stays `Deficit`. -/
namespace Introspection.PQSB.Script

/-! ## The run of a free position over a pool -/

/-- A position without a pin, as `p2wsh_pins.script_of` writes it for `i ≥ k`. -/
private theorem segwitPos_free {n c j : ℕ} (hcj : c ≤ j) :
    segwitPos n c j = [numOp (n + 3 * j - c), .roll, .roll, numOp (n + 3 * j - c + 1), .pick,
      .hash160, .equalVerify] := by
  simp [segwitPos, Nat.not_lt.mpr hcj]

/-- `<m> OP_PICK OP_HASH160 OP_EQUALVERIFY` on `y :: r` leaves `r`, and the item at depth `m`
    of the stack, hashed, is `y`. -/
private theorem run_check {env : Env} {pc m : ℕ} (hm : m < 256 ^ 3) {y : Bytes} {r s' : Stack}
    (h : run env pc [numOp m, .pick, .hash160, .equalVerify] (y :: r) = some s') :
    s' = r ∧ ∃ z, (y :: r)[m]? = some z ∧ hash160 env.H z = y := by
  obtain ⟨s2, h2, h3⟩ := run_cons_some (run_numOp_some h)
  rw [step_pick_numOp hm] at h2
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨s4, h4, h5⟩ := run_cons_some h3
  simp only [step, Option.some.injEq] at h4
  subst h4
  obtain ⟨s6, h6, h7⟩ := run_cons_some h5
  simp only [step] at h6
  split_ifs at h6 with heq
  simp only [Option.some.injEq] at h6
  subst h6
  simp only [run, Option.some.injEq] at h7
  exact ⟨h7.symm, z, hz, heq.symm⟩

/-- `<pool.length + k> OP_ROLL` over `pool.map p ++ rest` takes the item `rest[k]`. -/
private theorem roll_rest {n k : ℕ} {env : Env} {pc : ℕ} {p : Fin n → Bytes}
    {pool : List (Fin n)} {rest s2 : Stack} (hm : pool.length + k < 256 ^ 3)
    (h : step env pc .roll (encode ((pool.length + k : ℕ) : ℤ) :: (pool.map p ++ rest)) =
      some s2) :
    ∃ y, rest[k]? = some y ∧ s2 = y :: (pool.map p ++ rest.eraseIdx k) := by
  have hl : (pool.map p).length ≤ pool.length + k := by simp
  rw [step_roll_numOp hm, List.getElem?_append_right hl, List.length_map,
    Nat.add_sub_cancel_left] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨y, hy, by
    rw [List.eraseIdx_append_of_length_le hl, List.length_map, Nat.add_sub_cancel_left]⟩

/-- A free position over `pool.map p ++ rest` whose first fixed depth reaches the item `rest[k]`,
    the index `y`, a number `d`. Either the variable `OP_ROLL` takes the pool's entry of rank
    `d`, and the opening that the pick copies is `(rest.eraseIdx k)[k + 1]`, with HASH160 the
    entry's commitment; or it takes an item of `rest`, and the pool stays whole. -/
private theorem free_run {n k : ℕ} {env : Env} {pc : ℕ} {p : Fin n → Bytes}
    {pool : List (Fin n)} {rest s' : Stack} (hm : pool.length + k + 1 < 256 ^ 3)
    (h : run env pc [numOp (pool.length + k), .roll, .roll, numOp (pool.length + k + 1), .pick,
      .hash160, .equalVerify] (pool.map p ++ rest) = some s') :
    ∃ (y : Bytes) (d : ℕ), rest[k]? = some y ∧ decode y = some (d : ℤ) ∧
      ((∃ hd : d < pool.length, s' = (pool.eraseIdx d).map p ++ rest.eraseIdx k ∧
          ∃ z, (rest.eraseIdx k)[k + 1]? = some z ∧ hash160 env.H z = p pool[d]) ∨
        (pool.length ≤ d ∧ ∃ y', (rest.eraseIdx k)[d - pool.length]? = some y' ∧
          s' = pool.map p ++ (rest.eraseIdx k).eraseIdx (d - pool.length))) := by
  obtain ⟨s2, h2, h3⟩ := run_cons_some (run_numOp_some h)
  obtain ⟨y, hy, rfl⟩ := roll_rest (by omega) h2
  obtain ⟨s3, h4, h5⟩ := run_cons_some h3
  obtain ⟨d, hd, hcase⟩ := step_roll_pool h4
  refine ⟨y, d, hy, hd, ?_⟩
  rcases hcase with ⟨hdl, rfl⟩ | ⟨y', hle, hy', rfl⟩
  · obtain ⟨rfl, z, hz, hzh⟩ := run_check (by omega) h5
    have hl : ((pool.eraseIdx d).map p).length = pool.length - 1 := by
      rw [List.length_map, List.length_eraseIdx_of_lt hdl]
    rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega), hl,
      show pool.length + k - (pool.length - 1) = k + 1 by omega] at hz
    exact Or.inl ⟨hdl, rfl, z, hz, hzh⟩
  · obtain ⟨rfl, -⟩ := run_check (by omega) h5
    exact Or.inr ⟨hle, y', hy', rfl⟩

-- SLICE F1
/-- A free position from the exact state: exact again, or a deficit if its pick took a
    witness item. Needs the five items of the group of position `j` (`hw`) and depths that
    decode (`hD`); nothing about the signature checks or the commitments' bytes.

    Proof plan: `Exact` gives `s = pool.map p ++ kept w c j ++ w.drop (grp c j)` with
    `pool.length = n - j - c` and `(kept w c j).length = 4j`, so depth `n + 3j - c` is the
    index `w[grp c j]` (`step_roll_numOp`, `List.getElem?_append_right`). Then
    `step_roll_pool`: in the first case the copy at depth `n + 3j - c + 1` is `w[grp c j + 2]`
    and the new stack is `(pool.eraseIdx d).map p ++ kept w c (j + 1) ++ w.drop (grp c (j + 1))`;
    in the second the pool is unchanged. -/
theorem free_exact {n c j : ℕ} (env : Env) (p : Fin n → Bytes) (w : Stack) (hcj : c ≤ j)
    (hw : grp c j + 5 ≤ w.length) (hD : n + 3 * j + 1 < 256 ^ 3) {pc : ℕ} {s s' : Stack}
    (hs : Exact env.H p c w j s) (hrun : run env pc (segwitPos n c j) s = some s') :
    Exact env.H p c w (j + 1) s' ∨ Deficit p c (j + 1) s' := by
  obtain ⟨es, ts, pool, hes, hts, hnd, hlen, hpr, rfl, ho⟩ := hs
  have hK := length_kept w c j
  have hg : grp c (j + 1) = grp c j + 5 := by simp only [grp]; omega
  have e0 : w.drop (grp c j) = w.getD (grp c j) empty :: w.drop (grp c j + 1) :=
    drop_eq_getD_cons (by omega)
  have e1 : w.drop (grp c j + 1) = w.getD (grp c j + 1) empty :: w.drop (grp c j + 2) :=
    drop_eq_getD_cons (by omega)
  have e2 : w.drop (grp c j + 2) = w.getD (grp c j + 2) empty :: w.drop (grp c j + 3) :=
    drop_eq_getD_cons (by omega)
  have e3 : w.drop (grp c j + 3) = w.getD (grp c j + 3) empty :: w.drop (grp c j + 4) :=
    drop_eq_getD_cons (by omega)
  have e4 : w.drop (grp c j + 4) = w.getD (grp c j + 4) empty :: w.drop (grp c j + 5) :=
    drop_eq_getD_cons (by omega)
  have hm : n + 3 * j - c = pool.length + 4 * j := by simp only [used] at hlen; omega
  rw [segwitPos_free hcj, hm, List.append_assoc, e0] at hrun
  obtain ⟨y, d, hy, hdec, hcase⟩ := free_run (k := 4 * j) (by omega) hrun
  rw [List.getElem?_append_right (by omega), hK, Nat.sub_self, List.getElem?_cons_zero,
    Option.some.injEq] at hy
  subst hy
  rw [List.eraseIdx_append_of_length_le (by omega), hK, Nat.sub_self,
    List.eraseIdx_cons_zero] at hcase
  rcases hcase with ⟨hd, hs', z, hz, hzh⟩ | ⟨hle, y', hy', hs'⟩
  · -- the pick took the entry of rank `d`; the copy is the opening of the group
    rw [List.getElem?_append_right (by omega), hK, show 4 * j + 1 - 4 * j = 1 by omega, e1,
      e2] at hz
    obtain rfl : w.getD (grp c j + 2) empty = z := by simpa using hz
    refine Or.inl ⟨es ++ [pool[d]], ts, pool.eraseIdx d, by simp [hes], by rw [hts]; omega,
      hnd.sublist (List.eraseIdx_sublist _ _), ?_, poolRun_snoc_free hpr (by omega) hnd hd, ?_,
      ?_⟩
    · rw [List.length_eraseIdx_of_lt hd]
      simp only [used] at hlen ⊢
      omega
    · rw [hs', kept_succ, hg, e1, e2, e3, e4]
      simp
    · refine ho.snoc (d := d) ?_ ?_ ?_
      · rw [hes]
        exact hdec
      · rw [poolAfter_eq hpr]
        exact List.getElem?_eq_getElem hd
      · rw [hes]
        exact hzh
  · -- the pick took an item of the witness: the pool is whole
    exact Or.inr ⟨pool, _, by simp only [used] at hlen; omega,
      by simp only [used] at hlen ⊢; omega, hs'⟩

-- SLICE F2
/-- A free position from a deficit: still a deficit. The fixed depths reach below the pool
    (at most `n` commitments), and the variable `OP_ROLL` takes at most one commitment. -/
theorem free_deficit {n c j : ℕ} (env : Env) (p : Fin n → Bytes) (hcj : c ≤ j)
    (hD : n + 3 * j + 1 < 256 ^ 3) {pc : ℕ} {s s' : Stack} (hs : Deficit p c j s)
    (hrun : run env pc (segwitPos n c j) s = some s') : Deficit p c (j + 1) s' := by
  obtain ⟨pool, rest, hpn, hlt, rfl⟩ := hs
  obtain ⟨k, hk⟩ : ∃ k, n + 3 * j - c = pool.length + k :=
    ⟨n + 3 * j - c - pool.length, by omega⟩
  rw [segwitPos_free hcj, hk] at hrun
  obtain ⟨y, d, -, -, hcase⟩ := free_run (by omega) hrun
  rcases hcase with ⟨hd, rfl, -⟩ | ⟨hle, -, -, rfl⟩
  · refine ⟨pool.eraseIdx d, _, ?_, ?_, rfl⟩ <;> rw [List.length_eraseIdx_of_lt hd]
    · omega
    · simp only [used] at hlt ⊢
      omega
  · exact ⟨pool, _, hpn, by simp only [used] at hlt ⊢; omega, rfl⟩

end Introspection.PQSB.Script
