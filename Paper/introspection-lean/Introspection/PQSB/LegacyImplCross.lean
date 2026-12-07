import Introspection.PQSB.LegacyImplBasic

/-! The crossed blocks after slot 3: `CODESEPARATOR <C> ROLL <C> ROLL <C+1> ROLL <C+1> ROLL`
    and two checks, three times (`Legacy.crossC`).

    Plan of the proof. Before them the stack is `Xof ... (retOf w 4)` (`SlotInv` at 4, the
    groups used up): its last 14 items are `B0, Σ0`, then `B_i, A_i, T_i, Σ_i` for
    `i = 1, 2, 3`, and with `hlen` the item `T_1` is at depth `C = ζ_4 - 10`. The rolls take
    `T_i, A_i, Σ_i, B_i` (each later block finds the next group at the same depths), the checks
    read `(Σ_i, B_i)` then `(T_i, A_i)`; the last check is `OP_CHECKSIG`, whose result is the
    top item `x`, true by `castToBool`. -/
namespace Introspection.PQSB.Script
open Impl

private theorem crossOps_length (C : ℕ) (last : Bool) : (crossOps C last).length = 11 := rfl

/-- `<d> OP_ROLL` on a stack whose item `d` is `x`: `x` goes on top, the rest keeps its order. -/
private theorem run_roll_some {env : Env} {pc d : ℕ} {ops : List Op} {s : Stack} {x : Bytes}
    (hd : d < 256 ^ 3) (hx : s[d]? = some x) :
    run env pc (numOp d :: .roll :: ops) s = run env (pc + 2) ops (x :: s.eraseIdx d) := by
  rw [run_cons, step_numOp, Option.bind_some, run_cons, step_roll_numOp hd, hx]
  rfl

/-- The four rolls of a crossed block on `pre ++ [B, A, T, Σ] ++ post`, `B` at depth `C - 2`:
    `B, Σ, A, T` come to the top, in front of `pre ++ post`; the two checks start at `pc + 9`. -/
private theorem run_crossOps (env : Env) (pc : ℕ) (last : Bool) (pre post : Stack)
    (b a t σ : Bytes) (hbig : pre.length + 3 < 256 ^ 3) :
    run env pc (crossOps (pre.length + 2) last) (pre ++ b :: a :: t :: σ :: post) =
      run env (pc + 9) [.checkSigVerify, if last then .checkSig else .checkSigVerify]
        (b :: σ :: a :: t :: (pre ++ post)) := by
  have h2 : pre.length + 2 < 256 ^ 3 := by omega
  have h3 : pre.length + 2 + 1 < 256 ^ 3 := by omega
  have g1 : (pre ++ b :: a :: t :: σ :: post)[pre.length + 2]? = some t := by simp
  have e1 : (pre ++ b :: a :: t :: σ :: post).eraseIdx (pre.length + 2) =
      pre ++ b :: a :: σ :: post := by simp [List.eraseIdx_append_of_length_le]
  have g2 : (t :: (pre ++ b :: a :: σ :: post))[pre.length + 2]? = some a := by simp
  have e2 : (t :: (pre ++ b :: a :: σ :: post)).eraseIdx (pre.length + 2) =
      t :: (pre ++ b :: σ :: post) := by simp [List.eraseIdx_append_of_length_le]
  have g3 : (a :: t :: (pre ++ b :: σ :: post))[pre.length + 2 + 1]? = some σ := by simp
  have e3 : (a :: t :: (pre ++ b :: σ :: post)).eraseIdx (pre.length + 2 + 1) =
      a :: t :: (pre ++ b :: post) := by simp [List.eraseIdx_append_of_length_le]
  have g4 : (σ :: a :: t :: (pre ++ b :: post))[pre.length + 2 + 1]? = some b := by simp
  have e4 : (σ :: a :: t :: (pre ++ b :: post)).eraseIdx (pre.length + 2 + 1) =
      σ :: a :: t :: (pre ++ post) := by simp [List.eraseIdx_append_of_length_le]
  unfold crossOps
  rw [show run env pc (.codeSep :: _) _ = run env (pc + 1) _ _ from rfl,
    run_roll_some h2 g1, e1, run_roll_some h2 g2, e2, run_roll_some h3 g3, e3,
    run_roll_some h3 g4, e4]

/-- A block that is not the last passes its checks `(Σ, B)` and `(T, A)` and leaves
    `pre ++ post`. -/
private theorem cross_block_false {env : Env} {pc : ℕ} {pre post r : Stack} {b a t σ : Bytes}
    (hbig : pre.length + 3 < 256 ^ 3)
    (h : run env pc (crossOps (pre.length + 2) false) (pre ++ b :: a :: t :: σ :: post) =
      some r) :
    env.sigOk (pc + 9) σ b = true ∧ env.sigOk (pc + 9 + 1) t a = true ∧ r = pre ++ post := by
  rw [run_crossOps env pc false pre post b a t σ hbig] at h
  by_cases c1 : env.sigOk (pc + 9) σ b = true <;>
    by_cases c2 : env.sigOk (pc + 9 + 1) t a = true <;> simp [run, step, c1, c2] at h
  exact ⟨c1, c2, h.symm⟩

/-- The last block passes `(Σ, B)` and leaves the result of `(T, A)` on top of `pre ++ post`. -/
private theorem cross_block_true {env : Env} {pc : ℕ} {pre post r : Stack} {b a t σ : Bytes}
    (hbig : pre.length + 3 < 256 ^ 3)
    (h : run env pc (crossOps (pre.length + 2) true) (pre ++ b :: a :: t :: σ :: post) =
      some r) :
    env.sigOk (pc + 9) σ b = true ∧
      r = boolItem (env.sigOk (pc + 9 + 1) t a) :: (pre ++ post) := by
  rw [run_crossOps env pc true pre post b a t σ hbig] at h
  by_cases c1 : env.sigOk (pc + 9) σ b = true <;> simp [run, step, c1] at h
  exact ⟨c1, h.symm⟩

/-- The three crossed blocks on `pre ++ [B_i, A_i, T_i, Σ_i for i = 1, 2, 3]`: the six checks
    pass, the block `i` at `pc + 11 (i - 1)`. -/
private theorem cross_core (env : Env) (pc : ℕ) (pre : Stack)
    (b1 a1 t1 s1 b2 a2 t2 s2 b3 a3 t3 s3 : Bytes) (hbig : pre.length + 3 < 256 ^ 3)
    (x : Bytes) (s' : Stack)
    (hrun : run env pc (crossOps (pre.length + 2) false ++ crossOps (pre.length + 2) false ++
      crossOps (pre.length + 2) true)
      (pre ++ [b1, a1, t1, s1, b2, a2, t2, s2, b3, a3, t3, s3]) = some (x :: s'))
    (hx : castToBool x = true) :
    env.sigOk (pc + 9) s1 b1 = true ∧ env.sigOk (pc + 10) t1 a1 = true ∧
    env.sigOk (pc + 11 + 9) s2 b2 = true ∧ env.sigOk (pc + 11 + 10) t2 a2 = true ∧
    env.sigOk (pc + 22 + 9) s3 b3 = true ∧ env.sigOk (pc + 22 + 10) t3 a3 = true := by
  simp only [run_append, List.length_append, crossOps_length] at hrun
  obtain ⟨r2, h12, h3⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp h12
  obtain ⟨c1, c2, rfl⟩ := cross_block_false hbig h1
  obtain ⟨c3, c4, rfl⟩ := cross_block_false hbig h2
  obtain ⟨c5, h⟩ := cross_block_true hbig h3
  rw [(List.cons.inj h).1] at hx
  refine ⟨c1, c2, c3, c4, c5, ?_⟩
  cases hb : env.sigOk (pc + (11 + 11) + 9 + 1) t3 a3
  · simp [boolItem, castToBool, empty, hb] at hx
  · rfl

namespace Legacy
variable (L : Legacy)

/-- An accepting run of the crossed blocks passes their six signature checks. -/
theorem cross_run (hL : L.Ok) (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) (w p0 : Stack)
    (st : XState) (s : Stack) (hinv : L.SlotInv p J w p0 st 4 s)
    (hlen : (L.Xof p J st.u st.sc p0 (L.retOf w 4)).length = L.zeta 4) (env : Env) (pc : ℕ)
    (x : Bytes) (s' : Stack)
    (hrun : run env pc (L.crossC 1 ++ L.crossC 2 ++ L.crossC 3) s = some (x :: s'))
    (hx : castToBool x = true) : L.CrossOK env w pc := by
  obtain ⟨hs, hwl, -⟩ := hinv
  have e1 : L.ti 1 = L.t 0 := rfl
  have e2 : L.ti 2 = L.t 1 := rfl
  have e3 : L.ti 3 = L.t 2 := rfl
  have hG : L.G 4 = L.tsum := by
    simp [Legacy.G, Legacy.tsum, e1, e2, e3, List.range_succ]
    omega
  have hgs : L.grpStart 4 = L.items := by
    simp [Legacy.grpStart, Legacy.items, e1, e2, e3, List.range_succ]
    omega
  have hrest : L.rest w 4 = [] := List.drop_eq_nil_of_le (by omega)
  obtain ⟨pre, hX⟩ : ∃ pre : Stack, L.Xof p J st.u st.sc p0 (L.retOf w 4) =
      pre ++ [fld (L.grp w 1) (3 * L.ti 1), fld (L.grp w 1) (3 * L.ti 1 + 1),
        fld (L.grp w 1) (3 * L.ti 1 + 2), fld (L.grp w 1) (3 * L.ti 1 + 3),
        fld (L.grp w 2) (3 * L.ti 2), fld (L.grp w 2) (3 * L.ti 2 + 1),
        fld (L.grp w 2) (3 * L.ti 2 + 2), fld (L.grp w 2) (3 * L.ti 2 + 3),
        fld (L.grp w 3) (3 * L.ti 3), fld (L.grp w 3) (3 * L.ti 3 + 1),
        fld (L.grp w 3) (3 * L.ti 3 + 2), fld (L.grp w 3) (3 * L.ti 3 + 3)] :=
    ⟨(region L.K st.u st.sc).map (L.val p J) ++ p0 ++ [fld w 3, fld w 4], by
      simp [Legacy.Xof, Legacy.retOf, Legacy.kept, List.range_succ]⟩
  subst hs
  rw [hrest, List.append_nil, hX] at hrun
  rw [hX] at hlen
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hC : L.Cx = pre.length + 2 := by
    unfold Legacy.Cx
    unfold Legacy.zeta at hlen
    omega
  have hbig : pre.length + 3 < 256 ^ 3 := by
    have := hL.SK
    unfold Legacy.Cx at hC
    omega
  have hc1 : L.crossC 1 = crossOps (pre.length + 2) false := by simp [Legacy.crossC, hC]
  have hc2 : L.crossC 2 = crossOps (pre.length + 2) false := by simp [Legacy.crossC, hC]
  have hc3 : L.crossC 3 = crossOps (pre.length + 2) true := by simp [Legacy.crossC, hC]
  rw [hc1, hc2, hc3] at hrun
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ :=
    cross_core env pc pre _ _ _ _ _ _ _ _ _ _ _ _ hbig x s' hrun hx
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨d1, d2⟩
  · exact ⟨d3, d4⟩
  · exact ⟨d5, d6⟩

end Legacy

end Introspection.PQSB.Script
