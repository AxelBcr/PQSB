import Introspection.PQSB.LegacyImplBasic

/-! Slot 0 of the PQSB-legacy lock, and the stack at the start of slot 1.

    Plan of the proofs. `prefix_run` is `Script.legacy_opening` (`ScriptBridge.lean`) with
    more of the run kept: `legacy_checks` there gives the shape; here also the item count of
    `OP_DEPTH <items> OP_EQUALVERIFY` (the two encodings are equal and `items < 256^3`, so the
    counts are), the five signature checks (positions 4, 8, 15, 17, 19), the size check of
    `T0` (`D_0 ≤ 520`), and the stack after the selection. `start_inv`: the pushes put
    `pushItems` on top (`run_pushes`); `RetOK [B0, Σ0]` from the check of `(Σ0, B0)` at 19 and
    `CoreSig` (`Σ0` strict DER, `B0` a key, so not strict DER and of 33 or 65 bytes);
    `ScOK 1`: `vecs 1 4 = vecs 1 2 ++ vecs 2 4`. -/
namespace Introspection.PQSB.Script
open Impl

/-- Two numbers that encode alike are equal, when one of them fits an operand. -/
private theorem nat_eq_of_encode {a b : ℕ} (hb : b < 256 ^ 3)
    (h : encode (a : ℤ) = encode (b : ℤ)) : a = b := by
  have h1 := congrArg decode h
  rw [decode_encode_nat hb] at h1
  have := decode_encode h1
  omega

namespace Legacy
variable (L : Legacy)

/-- The scalar entries of vectors 1 to 3 are those of vector 1, then those of vectors 2, 3. -/
private theorem vecs_one_four : L.vecs 1 4 = L.vecs 1 2 ++ L.vecs 2 4 := by
  have h2 : L.off 2 = L.off 1 + L.Ni 1 := L.off_succ 1
  have h3 : L.off 3 = L.off 2 + L.Ni 2 := L.off_succ 2
  have h4 : L.off 4 = L.off 3 + L.Ni 3 := L.off_succ 3
  unfold Legacy.vecs
  rw [show L.off 4 - L.off 1 = (L.off 2 - L.off 1) + (L.off 4 - L.off 2) by omega,
    List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  show L.off 1 + (L.off 2 - L.off 1 + k) = L.off 2 + k
  omega

/-- Commitment `j` of vector 0, as `P0` and `pAt` read it. -/
private theorem pAt_P0 (p : Fin (L.S + L.K) → Bytes) (j : Fin (L.N 0)) :
    L.pAt p j = L.P0 p j := by
  have hj : (j : ℕ) < L.S + L.K := by
    have := j.isLt
    unfold Legacy.S
    omega
  simp [Legacy.pAt, Legacy.P0, hj]

/-- An execution of slot 0 that does not fail checks `Slot0OK` and leaves vector 0 without
    its selected commitment, `B0, Σ0`, and the groups of slots 1 to 3. -/
theorem prefix_run (hL : L.Ok) (pub : Bytes) (p : Fin (L.S + L.K) → Bytes) (env : Env)
    (w s : Stack) (hrun : run env 0 (legacyPrefix L.items (L.D 0) pub (L.P0 p)) w = some s) :
    L.Slot0OK pub p env w ∧
      s = (List.ofFn (L.P0 p)).eraseIdx (L.j0 w) ++ L.retOf w 1 ++ L.rest w 1 := by
  have hN := hL.N_pos 0
  have hSK := hL.SK
  have hts := hL.t_le
  have hD := hL.D_le 0
  have hNS : L.N 0 ≤ L.S := by
    unfold Legacy.S
    omega
  have h3 : (256 : ℕ) ^ 3 = 16777216 := by norm_num
  have hi : L.items < 256 ^ 3 := by
    unfold Legacy.items
    unfold Legacy.tsum at hts
    omega
  unfold legacyPrefix at hrun
  rw [List.append_assoc, run_append] at hrun
  obtain ⟨s1, h1, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨c, a, t, b, σ, r1, rfl, rfl, hlen', hc, ha, hDt', hb, hta, hbs⟩ :=
    legacy_checks_full h1
  have hlen := nat_eq_of_encode hi hlen'
  have hDt := nat_eq_of_encode (by omega) hDt'
  rw [run_append, run_pushes, Option.bind_some] at hrun
  obtain ⟨mi, r, z, j, rfl, hz, hz0, hj, hsha, hs⟩ :=
    legacy_select env (L.P0 p) hN (by omega) [] hrun
  obtain rfl := Option.some.inj hs
  have hNi : L.Ni 0 = L.N 0 := by simp [Legacy.Ni]
  have hDi : L.Di 0 = L.D 0 := by simp [Legacy.Di]
  have hj0 : L.j0 (c :: a :: t :: b :: σ :: mi :: r) = j := by
    have hnum : num mi = z.toNat := by simp [num, hz]
    have : L.j0 (c :: a :: t :: b :: σ :: mi :: r) = min (num mi) (L.Ni 0 - 1) := rfl
    rw [this, hnum, hNi]
    omega
  have hret : L.retOf (c :: a :: t :: b :: σ :: mi :: r) 1 = [b, σ] := by
    simp [Legacy.retOf, fld]
  have hrest : L.rest (c :: a :: t :: b :: σ :: mi :: r) 1 = r := by
    simp [Legacy.rest, Legacy.grpStart]
  refine ⟨?_, ?_⟩
  · unfold Legacy.Slot0OK
    refine ⟨hlen, ⟨z, hz, hz0⟩, ?_, ?_, hc, ha, hb, hta, hbs⟩
    · rw [hj0, L.pAt_P0]
      exact hsha
    · rw [hDi]
      exact hDt
  · rw [hj0, hret, hrest]
    simp

/-- After the pushes, the stack is that of the start of slot 1. -/
theorem start_inv (hL : L.Ok) (pub : Bytes) (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes)
    (hpd : ∀ m, isStrictDer (L.pAt p m).val = false) (env : Env) (henv : CoreSig env)
    (w : Stack) (h0 : L.Slot0OK pub p env w) :
    L.SlotInv p J w ((List.ofFn (L.P0 p)).eraseIdx (L.j0 w)) L.st1 1
      (L.pushItems p J ++ ((List.ofFn (L.P0 p)).eraseIdx (L.j0 w) ++ L.retOf w 1 ++
        L.rest w 1)) := by
  unfold Legacy.Slot0OK at h0
  obtain ⟨hlen, -, -, -, -, -, -, -, hbs⟩ := h0
  have hN := hL.N_pos 0
  obtain ⟨hsig, hB⟩ := henv.sig _ _ _ hbs
  have hNi : L.Ni 0 = L.N 0 := by simp [Legacy.Ni]
  have hj : L.j0 w < L.N 0 := by
    unfold Legacy.j0
    rw [hNi]
    omega
  have hB' := hB.length
  have h1 : L.off 1 = L.Ni 0 := by simp [Legacy.off]
  unfold Legacy.SlotInv
  refine ⟨?_, hlen, List.nodup_nil, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Legacy.Xof, Legacy.pushItems, Legacy.st1, List.append_assoc]
  · simp [Legacy.st1]
  · simp [Legacy.st1, Legacy.G]
  · unfold Legacy.ScOK
    refine ⟨L.vecs 1 2, L.vecs_one_four, List.Sublist.refl _, ?_⟩
    show (L.vecs 1 2).length = L.off 2 - L.Ni 0 - (1 - 1)
    simp only [Legacy.vecs, List.length_map, List.length_range]
    omega
  · rw [List.length_eraseIdx_of_lt (by rw [List.length_ofFn]; omega), List.length_ofFn, hNi]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_eraseIdx hx)
    rw [← L.pAt_P0 p i]
    exact hpd _
  · have hret : L.retOf w 1 = [fld w 3, fld w 4] := by simp [Legacy.retOf]
    rw [hret]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk _
      have hk0 : k = 0 := by
        simp at hk
        omega
      subst hk0
      simp
      omega
    · intro x hx
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx
      cases h : isStrictDer (fld w 3).val
      · rfl
      · exact absurd hB (not_pubKey_of_der h)
    · simpa using hsig
    · show 4 < (fld w 3).val.length
      omega

end Legacy

end Introspection.PQSB.Script
