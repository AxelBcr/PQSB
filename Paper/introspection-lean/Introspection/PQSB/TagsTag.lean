import Introspection.PQSB.TagsLook
import Introspection.PQSB.ScriptPoolPin

/-! A tag check of the lock with tags: `stepOps n σ (.tag g qs j a)` =
    `<d_0> OP_ROLL ... <d_(m-1)> OP_ROLL` (the numbers of the positions `qs`), `joinOps j`,
    `OP_ROLL` (variable), `<d> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY` (the tag).

    * `tagStep_exact`: from `TExact`, the fixed `OP_ROLL`s take the witness items of the numbers
      exactly (their labels are left under the pool, `stepOk`); the join decodes each copy (so
      each has at most 4 bytes) and computes `J = joinVal j` of their numbers (`wnum`). The
      variable `OP_ROLL` takes the item at depth `J`: a copy (`J < a`), and then the
      `OP_EQUALVERIFY` compares a 20-byte RIPEMD160 with at most 4 bytes and fails; the pool's
      entry of rank `J - a`, which the rule takes (`takeAt`), and the tag check gives
      `RIPEMD160(tag g) = p t`: `TExact` after the step; or an item under the pool, and the pool
      keeps one commitment more than the layout leaves: `TDeficit`.
    * `tagStep_deficit`: from `TDeficit`, each fixed `OP_ROLL` reaches under the pool (its depth is
      at least `n` plus the items above the pool, `stepOk`), the join leaves the copies of at
      most 4 bytes on top, and the variable `OP_ROLL` takes at most one commitment, as many as
      the layout takes, or a copy, and the run fails: still `TDeficit`. -/
namespace Introspection.PQSB.Script

/-! ## The fetches of a group's numbers -/

/-- The numbers fetched for the positions `qs` sit above the pool, the last one on top. -/
theorem fetchState_above : ∀ (qs : List ℕ) (σ : TState),
    (fetchState qs σ).above = qs.reverse.map TLabel.idx ++ σ.above
  | [], _ => rfl
  | q :: qs, σ => by simp [fetchState, fetchState_above qs]

/-- The fetches take no commitment. -/
theorem fetchState_taken : ∀ (qs : List ℕ) (σ : TState),
    (fetchState qs σ).pos = σ.pos ∧ (fetchState qs σ).grp = σ.grp
  | [], _ => ⟨rfl, rfl⟩
  | _ :: qs, _ => fetchState_taken qs _

/-- The fetches move labels from under the pool to above it. -/
theorem fetchState_length : ∀ (qs : List ℕ) (σ : TState), fetchOk qs σ = true →
    (fetchState qs σ).above.length + (fetchState qs σ).below.length =
      σ.above.length + σ.below.length
  | [], _, _ => rfl
  | q :: qs, σ, hok => by
    simp only [fetchOk, Bool.and_eq_true, List.contains_iff_mem] at hok
    have h1 := List.length_erase_of_mem hok.1.1
    have h2 := List.length_pos_of_mem hok.1.1
    simp only [fetchState, fetchState_length qs _ hok.2, List.length_cons]
    omega

/-- Taking the item of a label from under the pool. -/
theorem eraseIdx_below {h c : ℕ} {w : Stack} {l : List TLabel} {x : TLabel} (hx : x ∈ l)
    (W : Stack) : (l.map (TLabel.val h c w) ++ W).eraseIdx (l.idxOf x) =
      (l.erase x).map (TLabel.val h c w) ++ W := by
  rw [List.eraseIdx_append_of_lt_length (by simpa using List.idxOf_lt_length_of_mem hx),
    List.eraseIdx_map, ← List.erase_eq_eraseIdx_of_idxOf rfl]

/-- The fixed `OP_ROLL`s of the numbers, from an exact state: each takes its number's witness
    item from under the pool. -/
theorem fetch_exact {n h c : ℕ} {env : Env} {p : Fin n → Bytes} {w : Stack}
    {pool : List (Fin n)} {R : Stack} : ∀ (qs : List ℕ) (σ : TState) (pc : ℕ) (s' : Stack),
      fetchOk qs σ = true → n + σ.above.length + σ.below.length < 256 ^ 3 →
      pool.length + σ.taken = n →
      run env pc (fetchOps n qs σ) (σ.above.map (TLabel.val h c w) ++
        (pool.map p ++ (σ.below.map (TLabel.val h c w) ++ R))) = some s' →
      s' = (fetchState qs σ).above.map (TLabel.val h c w) ++
        (pool.map p ++ ((fetchState qs σ).below.map (TLabel.val h c w) ++ R))
  | [], _, _, _, _, _, _, hrun => by
    simp only [fetchOps, run, Option.some.injEq] at hrun
    exact hrun.symm
  | q :: qs, σ, pc, s', hok, hD, hpool, hrun => by
    simp only [fetchOk, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hok
    obtain ⟨⟨hmem, -⟩, hok⟩ := hok
    have hi := List.idxOf_lt_length_of_mem hmem
    have hl := List.length_erase_of_mem hmem
    simp only [fetchOps] at hrun
    obtain ⟨s1, e1, hrun⟩ := run_cons_some (run_numOp_some hrun)
    obtain ⟨z, hz, rfl⟩ := roll_at e1 (by omega)
      (pre := σ.above.map (TLabel.val h c w) ++ pool.map p)
      (rest := σ.below.map (TLabel.val h c w) ++ R) (List.append_assoc _ _ _).symm
      (σ.below.idxOf (.idx q)) (by simp only [List.length_append, List.length_map]; omega)
    rw [getElem?_below hmem, Option.some.injEq] at hz
    subst hz
    rw [eraseIdx_below hmem] at hrun
    exact fetch_exact qs _ _ s' hok (by simp only [List.length_cons]; omega) hpool
      (by simpa only [List.map_cons, List.cons_append, List.append_assoc] using hrun)

/-- The fixed `OP_ROLL`s of the numbers, from a deficit: each reaches under the pool (its depth
    is at least `n` plus the items above the pool) and puts an item on top. -/
theorem fetch_deficit {n : ℕ} {env : Env} {p : Fin n → Bytes} {pool : List (Fin n)}
    (hpool : pool.length ≤ n) : ∀ (qs : List ℕ) (σ : TState) (pc : ℕ) (a rest s' : Stack),
      fetchOk qs σ = true → n + σ.above.length + σ.below.length < 256 ^ 3 →
      a.length = σ.above.length →
      run env pc (fetchOps n qs σ) (a ++ (pool.map p ++ rest)) = some s' →
      ∃ cs rest', cs.length = qs.length ∧ s' = cs ++ (a ++ (pool.map p ++ rest'))
  | [], _, _, _, rest, _, _, _, _, hrun => by
    simp only [fetchOps, run, Option.some.injEq] at hrun
    exact ⟨[], rest, rfl, by rw [← hrun, List.nil_append]⟩
  | q :: qs, σ, pc, a, rest, s', hok, hD, ha, hrun => by
    simp only [fetchOk, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hok
    obtain ⟨⟨hmem, hle⟩, hok⟩ := hok
    have hi := List.idxOf_lt_length_of_mem hmem
    have hl := List.length_erase_of_mem hmem
    simp only [fetchOps] at hrun
    obtain ⟨s1, e1, hrun⟩ := run_cons_some (run_numOp_some hrun)
    obtain ⟨z, -, rfl⟩ := roll_at e1 (by omega) (pre := a ++ pool.map p) (rest := rest)
      (List.append_assoc _ _ _).symm
      (σ.above.length + (n - σ.taken) + σ.below.idxOf (.idx q) - (a.length + pool.length))
      (by simp only [List.length_append, List.length_map]; omega)
    obtain ⟨cs, rest', hcs, rfl⟩ := fetch_deficit hpool qs _ _ (z :: a) _ s' hok
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons, ha])
      (by simpa only [List.cons_append, List.append_assoc] using hrun)
    exact ⟨cs ++ [z], rest', by simp [hcs], by simp⟩

/-! ## The join and the tag check -/

/-- An operand decodes only if it has at most 4 bytes. -/
theorem length_le_of_decode {b : Bytes} {v : ℤ} (h : decode b = some v) :
    b.val.length ≤ 4 := by
  by_contra hc
  rw [decode_of_four_lt (by omega)] at h
  cases h

/-- The join of the copies `cs` on top (copy 0 lowest): each copy is a number (at most 4
    bytes), and the joined number of their values is pushed on top of them. -/
theorem run_join {env : Env} {pc j : ℕ} {cs S s' : Stack}
    (hj : j = 2 ∧ cs.length = 2 ∨ (j = 3 ∨ j = 4) ∧ cs.length = 3)
    (h : run env pc (joinOps j) (cs ++ S) = some s') :
    (∀ x ∈ cs, x.val.length ≤ 4) ∧
      s' = encode (joinVal j (cs.reverse.map fun x => (decode x).getD 0)) :: (cs ++ S) := by
  rcases hj with ⟨rfl, hl⟩ | ⟨hj, hl⟩
  · obtain ⟨x1, x0, rfl⟩ := List.length_eq_two.mp hl
    obtain ⟨v0, h0⟩ : ∃ v, decode x0 = some v := by
      cases h0 : decode x0
      · simp [joinOps, run, step, h0] at h
      · exact ⟨_, rfl⟩
    obtain ⟨v1, h1⟩ : ∃ v, decode x1 = some v := by
      cases h1 : decode x1
      · simp [joinOps, run, step, h0, h1] at h
      · exact ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, decode (encode (v0 - v1)) = some u := by
      cases hu : decode (encode (v0 - v1))
      · simp [joinOps, run, step, h0, h1, hu] at h
      · exact ⟨_, rfl⟩
    obtain rfl := decode_encode hu
    simp [joinOps, run, step, h0, h1, hu] at h
    subst h
    exact ⟨by simp [length_le_of_decode h0, length_le_of_decode h1], by simp [joinVal, h0, h1]⟩
  · obtain ⟨x2, x1, x0, rfl⟩ := List.length_eq_three.mp hl
    obtain ⟨v1, h1⟩ : ∃ v, decode x1 = some v := by
      cases h1 : decode x1
      · rcases hj with rfl | rfl <;> simp [joinOps, run, step, h1] at h
      · exact ⟨_, rfl⟩
    obtain ⟨v2, h2⟩ : ∃ v, decode x2 = some v := by
      cases h2 : decode x2
      · rcases hj with rfl | rfl <;> simp [joinOps, run, step, h1, h2] at h
      · exact ⟨_, rfl⟩
    obtain ⟨v0, h0⟩ : ∃ v, decode x0 = some v := by
      cases h0 : decode x0
      · rcases hj with rfl | rfl <;> simp [joinOps, run, step, h1, h2, h0] at h
      · exact ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, decode (encode (v1 - v2)) = some u := by
      cases hu : decode (encode (v1 - v2))
      · rcases hj with rfl | rfl <;> simp [joinOps, run, step, h1, h2, h0, hu] at h
      · exact ⟨_, rfl⟩
    obtain rfl := decode_encode hu
    refine ⟨by simp [length_le_of_decode h0, length_le_of_decode h1, length_le_of_decode h2],
      ?_⟩
    rcases hj with rfl | rfl
    · simp [joinOps, run, step, h1, h2, h0, hu] at h
      subst h
      simp [joinVal, h0, h1, h2]
      ring_nf
    · simp [joinOps, run, step, h1, h2, h0, hu] at h
      subst h
      simp [joinVal, h0, h1, h2]
      ring_nf

/-- `<k> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY` on `y` over `pre ++ rest`, the depth `k` reaching
    under `pre`: RIPEMD160 of the item it takes is `y`, and both leave. -/
theorem run_tagCheck {env : Env} {pc k : ℕ} (hk : k < 256 ^ 3) {y : Bytes} {pre rest s' : Stack}
    (hi : pre.length + 1 ≤ k)
    (h : run env pc [numOp k, .roll, .ripemd160, .equalVerify] (y :: (pre ++ rest)) = some s') :
    ∃ i z, k = pre.length + 1 + i ∧ rest[i]? = some z ∧ ripemd160 env.H z = y ∧
      s' = pre ++ rest.eraseIdx i := by
  obtain ⟨s1, e1, h⟩ := run_cons_some (run_numOp_some h)
  obtain ⟨z, hz, rfl⟩ := roll_at e1 hk (pre := y :: pre) (rest := rest) rfl
    (k - (pre.length + 1)) (by simp only [List.length_cons]; omega)
  obtain ⟨s2, e2, h⟩ := run_cons_some h
  simp only [step, Option.some.injEq] at e2
  subst e2
  obtain ⟨s3, e3, h⟩ := run_cons_some h
  obtain ⟨b, e3⟩ := step_equalVerify_some e3
  simp only [List.cons_append, List.cons.injEq] at e3
  obtain ⟨rfl, hy, rfl⟩ := e3
  simp only [run, Option.some.injEq] at h
  exact ⟨_, z, by omega, hz, hy.symm, h.symm⟩

/-- An item of at most 4 bytes is no RIPEMD160 output. -/
theorem ripemd160_ne_of_le_four {H : Point → Answer} {z y : Bytes} (hy : y.val.length ≤ 4) :
    ripemd160 H z ≠ y := by
  intro he
  rw [← he, ripemd160, length_read_of_ne (by decide)] at hy
  omega

/-! ## The tag check -/

/-- A tag check from an exact state: exact or a deficit after it. -/
theorem tagStep_exact {n h c : ℕ} (env : Env) (p : Fin n → Bytes) (w : Stack) {σ : TState}
    {g : ℕ} {qs : List ℕ} {j a : ℕ} (hok : stepOk σ (.tag g qs j a) = true)
    (hD : n + σ.above.length + σ.below.length + 2 < 256 ^ 3) {done : List TStep} {pc : ℕ}
    {s s' : Stack} (hx : TExact env.H p h c w done σ s)
    (hrun : run env pc (stepOps n σ (.tag g qs j a)) s = some s') :
    TExact env.H p h c w (done ++ [.tag g qs j a]) (σ.next (.tag g qs j a)) s' ∨
      TDeficit p (σ.next (.tag g qs j a)) s' := by
  obtain ⟨es, ts, pool, hrule, hes, hts, hpool, habove, rfl, hH, hT⟩ := hx
  simp only [stepOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨rfl, hf⟩, hj⟩, rfl⟩, hmem⟩, hle⟩ := hok
  have hA := fetchState_above qs σ
  obtain ⟨hP, hG⟩ := fetchState_taken qs σ
  have hL := fetchState_length qs σ hf
  have hi := List.idxOf_lt_length_of_mem hmem
  have ht1 : (fetchState qs σ).taken = σ.taken := by simp [TState.taken, hP, hG]
  have hpn : pool.length ≤ n := by omega
  -- the fetches, then the join
  simp only [stepOps, List.append_assoc] at hrun
  rw [run_append] at hrun
  obtain ⟨s1, h1, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  rw [run_append] at hrun
  obtain ⟨s2, h2, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  have hs1 := fetch_exact qs σ pc s1 hf (by omega) hpool h1
  obtain ⟨cs, hcs_def⟩ : ∃ cs, cs = (qs.reverse.map TLabel.idx).map (TLabel.val h c w) :=
    ⟨_, rfl⟩
  have hcs : cs.length = qs.length := by simp [hcs_def]
  have hpre : (fetchState qs σ).above.map (TLabel.val h c w) = cs ++ σ.above.map
      (TLabel.val h c w) := by rw [hA, List.map_append, hcs_def]
  rw [hs1, hpre, List.append_assoc] at h2
  obtain ⟨hc4, rfl⟩ := run_join (by rw [hcs]; exact hj) h2
  have hwn : (cs.reverse.map fun x => (decode x).getD 0) = qs.map (wnum w) := by
    simp [hcs_def, wnum, TLabel.val, TLabel.at]
  have hab1 : ∀ x ∈ (fetchState qs σ).above, (TLabel.val h c w x).val.length ≤ 4 := by
    rw [hA]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hc4 _ (by rw [hcs_def]; exact List.mem_map_of_mem hx)
    · exact habove x hx
  have hpl : (fetchState qs σ).above.length = σ.above.length + qs.length := by
    rw [hA, List.length_append, List.length_map, List.length_reverse]
    omega
  have ht' : (σ.next (.tag σ.grp qs j (σ.above.length + qs.length))).taken = σ.taken + 1 := by
    simp only [TState.next, TState.taken, hP, hG]
    omega
  rw [hwn, ← List.append_assoc cs, ← hpre] at hrun
  -- the variable `OP_ROLL`, then the tag check
  obtain ⟨s3, e3, hrun⟩ := run_cons_some hrun
  obtain ⟨z0, hd, ⟨y, hy, -, rfl⟩ | ⟨d', hdl, hz0, rfl⟩ | ⟨y, i0, -, -, rfl⟩⟩ := roll_pre e3
  · -- a number above the pool: at most 4 bytes against a 20-byte RIPEMD160
    exfalso
    obtain ⟨-, z, -, -, hzy, -⟩ :=
      run_tagCheck (pre := []) (by omega) (by simp only [List.length_nil]; omega) hrun
    exact ripemd160_ne_of_le_four (val_le_four hab1 y hy) hzy
  · -- the pool's entry of rank `J - a`
    left
    have hJ := decode_encode hd
    simp only [List.length_map] at hz0
    have hl' := List.length_eraseIdx_of_lt hdl
    rw [← List.append_assoc] at hrun
    obtain ⟨i, z, hki, hz, hzy, rfl⟩ :=
      run_tagCheck (pre := (fetchState qs σ).above.map (TLabel.val h c w) ++
        (pool.eraseIdx d').map p) (by omega)
        (by simp only [List.length_append, List.length_map]; omega) hrun
    simp only [List.length_append, List.length_map] at hki
    obtain rfl : i = (fetchState qs σ).below.idxOf (.tag σ.grp) := by omega
    rw [getElem?_below hmem, Option.some.injEq] at hz
    subst hz
    have htake : takeAt pool (joinVal j (qs.map (wnum w)) -
        ((σ.above.length : ℤ) + (qs.length : ℤ))) = some (pool[d'], pool.eraseIdx d') :=
      takeAt_eq_some.mpr ⟨_, by rw [← hJ, hz0]; push_cast; omega, hdl, rfl, rfl⟩
    refine ⟨es, ts ++ [pool[d']], pool.eraseIdx d', ?_, by simp [TState.next, hes, hP],
      by simp [TState.next, hts, hG], by omega, hab1, ?_, hH, ?_⟩
    · rw [tagRun_append, hrule, Option.bind_some]
      simp [tagRun, htake]
    · rw [eraseIdx_below hmem]
      simp only [TState.next, List.append_assoc]
    · intro g' hg'
      rcases Nat.lt_or_ge g' ts.length with hlt | hge
      · rw [List.getElem_append_left hlt]
        exact hT g' hlt
      · obtain rfl : g' = ts.length := by simp at hg'; omega
        rw [← hts] at hzy
        simpa using hzy
  · -- an item under the pool: one commitment more than the layout leaves
    right
    rw [← List.append_assoc] at hrun
    obtain ⟨-, -, -, -, -, rfl⟩ :=
      run_tagCheck (pre := (fetchState qs σ).above.map (TLabel.val h c w) ++ pool.map p)
        (by omega) (by simp only [List.length_append, List.length_map]; omega) hrun
    exact ⟨_, pool, _, by simp [TState.next], val_le_four hab1, hpn, by omega, rfl⟩

/-- A tag check from a deficit: still a deficit. -/
theorem tagStep_deficit {n : ℕ} (env : Env) (p : Fin n → Bytes) {σ : TState} {g : ℕ}
    {qs : List ℕ} {j a : ℕ} (hok : stepOk σ (.tag g qs j a) = true)
    (hD : n + σ.above.length + σ.below.length + 2 < 256 ^ 3) {pc : ℕ} {s s' : Stack}
    (hx : TDeficit p σ s) (hrun : run env pc (stepOps n σ (.tag g qs j a)) s = some s') :
    TDeficit p (σ.next (.tag g qs j a)) s' := by
  obtain ⟨a0, pool, rest, ha, ha4, hpn, hlt, rfl⟩ := hx
  simp only [stepOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨-, hf⟩, hj⟩, rfl⟩, hmem⟩, hle⟩ := hok
  have hA := fetchState_above qs σ
  obtain ⟨hP, hG⟩ := fetchState_taken qs σ
  have hL := fetchState_length qs σ hf
  have hi := List.idxOf_lt_length_of_mem hmem
  have ht1 : (fetchState qs σ).taken = σ.taken := by simp [TState.taken, hP, hG]
  -- the fetches reach under the pool, then the join
  simp only [stepOps, List.append_assoc] at hrun
  rw [run_append] at hrun
  obtain ⟨s1, h1, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  rw [run_append] at hrun
  obtain ⟨s2, h2, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨cs, rest1, hcs, rfl⟩ := fetch_deficit hpn qs σ pc a0 rest s1 hf (by omega) ha h1
  obtain ⟨hc4, rfl⟩ := run_join (by rw [hcs]; exact hj) h2
  rw [← List.append_assoc cs] at hrun
  have hpre4 : ∀ y ∈ cs ++ a0, y.val.length ≤ 4 := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    exacts [hc4 y hy, ha4 y hy]
  have hpl : (cs ++ a0).length = (fetchState qs σ).above.length := by
    rw [hA, List.length_append, List.length_append, List.length_map, List.length_reverse, hcs,
      ha]
  have ht' : (σ.next (.tag g qs j (σ.above.length + qs.length))).taken = σ.taken + 1 := by
    simp only [TState.next, TState.taken, hP, hG]
    omega
  -- the variable `OP_ROLL`, then the tag check
  obtain ⟨s3, e3, hrun⟩ := run_cons_some hrun
  obtain ⟨z0, -, ⟨y, hy, -, rfl⟩ | ⟨d', hdl, -, rfl⟩ | ⟨y, i0, -, -, rfl⟩⟩ := roll_pre e3
  · exfalso
    obtain ⟨-, z, -, -, hzy, -⟩ :=
      run_tagCheck (pre := []) (by omega) (by simp only [List.length_nil]; omega) hrun
    exact ripemd160_ne_of_le_four (hpre4 y hy) hzy
  · have hl' := List.length_eraseIdx_of_lt hdl
    rw [← List.append_assoc] at hrun
    obtain ⟨-, -, -, -, -, rfl⟩ :=
      run_tagCheck (pre := cs ++ a0 ++ (pool.eraseIdx d').map p)
        (by omega) (by simp only [List.length_append, List.length_map] at hpl ⊢; omega) hrun
    exact ⟨_, _, _, hpl, hpre4, by omega, by omega, rfl⟩
  · rw [← List.append_assoc] at hrun
    obtain ⟨-, -, -, -, -, rfl⟩ :=
      run_tagCheck (pre := cs ++ a0 ++ pool.map p)
        (by omega) (by simp only [List.length_append, List.length_map] at hpl ⊢; omega) hrun
    exact ⟨_, _, _, hpl, hpre4, hpn, by omega, rfl⟩

end Introspection.PQSB.Script
