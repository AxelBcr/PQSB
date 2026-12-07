import Introspection.PQSB.LegacyImplBasic

/-! One selector of a slot, on any stack.

    `<d1> ROLL DUP PICK <d2> ROLL Open_i EQUALVERIFY ROLL` with `d1 = ζ + t - k`,
    `d2 = ζ + 2t + 1 - 2k`: the item `x1` at depth `d1` goes on top and is the index `n`; `DUP
    PICK` copies item `n` of the stack under the copy (`x1` itself for `n = 0`); `<d2> ROLL`
    takes the opening from below the two; `Open_i` of it must equal the copy, a 20-byte digest,
    so `n ≠ 0` (`x1` has at most 4 bytes); the last `ROLL` reads `x1` again.

    Plan of the proof. As `Script.segwit_opening` (`ScriptBridge.lean`): `run_cons_some`,
    `step_roll_numOp`, `step_pick_numOp`, `run_openOps`, `step_equalVerify_some`; the
    lengths of `openHash` from `length_read_of_ne`. -/
namespace Introspection.PQSB.Script
open Impl

/-- `Open_i` gives a 20-byte digest, whatever `i` is. -/
private theorem length_openHash (H : Point → Answer) (i : ℕ) (x : Bytes) :
    (openHash H i x).val.length = 20 := by
  have h20 : ∀ y, (ripemd160 H y).val.length = 20 := fun _ => length_read_of_ne (by decide) _
  match i with
  | 0 => exact h20 _
  | 1 => exact h20 _
  | 2 => exact h20 _
  | n + 3 => exact h20 _

private theorem fld_of_getElem? {g : Stack} {k : ℕ} {x : Bytes} (h : g[k]? = some x) :
    fld g k = x := by
  simp [fld, List.getD_eq_getElem?_getD, h]

private theorem lt_of_getElem? {g : Stack} {k : ℕ} {x : Bytes} (h : g[k]? = some x) :
    k < g.length := by
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
  exact hk

/-- `sel_run` with the two depths as variables (`d2 ≥ 2` is what `k < t` gives). -/
private theorem sel_aux {env : Env} {pc i d1 d2 : ℕ} (hd1 : d1 < 256 ^ 3) (hd2 : 2 ≤ d2)
    (hd2' : d2 < 256 ^ 3) {s s' : Stack}
    (h : run env pc ([numOp d1, .roll, .dup, .pick, numOp d2, .roll] ++ openOps i ++
      [.equalVerify, .roll]) s = some s') : SelRun env.H i d1 d2 s s' := by
  obtain ⟨m, rfl⟩ : ∃ m, d2 = m + 2 := ⟨d2 - 2, by omega⟩
  simp only [List.cons_append, List.nil_append] at h
  -- `<d1> ROLL`: the item `x1` goes on top
  obtain ⟨s1, e1, h⟩ := run_cons_some (run_numOp_some h)
  rw [step_roll_numOp hd1] at e1
  obtain ⟨x1, hx1, rfl⟩ := Option.map_eq_some_iff.mp e1
  -- `DUP PICK`: `y` is item `n` of `x1 :: s.eraseIdx d1`
  have h := run_step_eq rfl h
  obtain ⟨s3, e3, h⟩ := run_cons_some h
  simp only [step] at e3
  obtain ⟨z, hz, e3⟩ := Option.bind_eq_some_iff.mp e3
  split_ifs at e3 with hneg
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp e3
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩
  simp only [Int.toNat_natCast] at hy
  -- `<m + 2> ROLL`: the opening `o`, below `y` and `x1`
  obtain ⟨s5, e5, h⟩ := run_cons_some (run_numOp_some h)
  rw [step_roll_numOp hd2', List.getElem?_cons_succ, List.getElem?_cons_succ] at e5
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp e5
  rw [List.eraseIdx_cons_succ, List.eraseIdx_cons_succ] at h
  -- `Open_i EQUALVERIFY`
  rw [run_append, run_openOps, Option.bind_some] at h
  obtain ⟨s7, e7, h⟩ := run_cons_some h
  simp only [step] at e7
  split_ifs at e7 with heq
  simp only [Option.some.injEq] at e7
  subst e7
  -- the last `ROLL` reads `x1` again
  obtain ⟨s8, e8, h⟩ := run_cons_some h
  simp only [step] at e8
  obtain ⟨z', hz', e8⟩ := Option.bind_eq_some_iff.mp e8
  rw [hz, Option.some.injEq] at hz'
  subst hz'
  split_ifs at e8
  simp only [Int.toNat_natCast] at e8
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp e8
  simp only [run, Option.some.injEq] at h
  subst h
  -- `x1` is a number, so at most 4 bytes: it is not the 20-byte copy, and `n ≠ 0`
  have hxl : x1.val.length ≤ 4 := by
    by_contra hc
    simp [decode_of_four_lt (not_le.mp hc)] at hz
  unfold SelRun
  simp only [Nat.add_sub_cancel]
  refine ⟨n, lt_of_getElem? hx1, by rw [fld_of_getElem? hx1]; exact hz, ?_, lt_of_getElem? ho,
    lt_of_getElem? hw, ?_, by rw [fld_of_getElem? hw]⟩
  · by_contra hn0
    obtain rfl : n = 0 := by omega
    rw [List.getElem?_cons_zero, Option.some.injEq] at hy
    have h20 := length_openHash env.H i o
    rw [← heq, ← hy] at h20
    omega
  · rw [fld_of_getElem? hx1, fld_of_getElem? ho, fld_of_getElem? hy]
    exact heq.symm

/-- A selector that does not fail is described by `SelRun`. -/
theorem sel_run {env : Env} {pc ζ t i k : ℕ} (hk : k < t) (hsmall : ζ + 2 * t + 1 < 256 ^ 3)
    {s s' : Stack} (h : run env pc (selOpsG ζ t i k) s = some s') :
    SelRun env.H i (ζ + t - k) (ζ + 2 * t + 1 - 2 * k) s s' := by
  exact sel_aux (by omega) (by omega) (by omega) h

end Introspection.PQSB.Script
