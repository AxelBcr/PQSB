import Introspection.PQSB.LegacyImplBasic

/-! The tail of a slot: `<ζ+t+3> PICK SIZE <D> EQUALVERIFY <t+2> <ζ+t+4> PICK`, `t` times
    `<ζ+t+3> ROLL`, `<ζ+t+4> PICK <t+2> CHECKMULTISIGVERIFY` (`msOpsG ζ t D`), after the three
    outcomes of the selectors.

    * `ms_honest`: the dummies taken `Zs`, `σ`, the empty item, `X2` (`Λ` at depth `ζ`), the
      keys, `B, A, T, Σ`: the copies are `T, A, B`, the keys rolled are `pub_0 .. pub_(t-1)`,
      the signatures `T, Zs, σ`, the dummy is the empty item; `|T| = D`.
    * `ms_doom`: the fetches stay below the top `t + 2` items (`t + 2 ≤ ζ`), so the
      signatures are `T'` and the top `t + 1` items, one of which is not strict DER: with
      `CoreSig` the multisig fails.
    * `ms_shift`: `Λ` is at depth `ζ + 1`, then `ζ + 4` after the copies and the count; the key
      fetches at `ζ + t + 3` take items `t - 1, ..., 0` places below it, the last is `Λ`, a
      strict DER item, which `CoreSig` refuses as a key.

    Plan of the proofs. `run_append` on the three parts; `step_pick_numOp`,
    `step_roll_numOp`; the multisig through `Script.multisig` with `decode_encode_nat`. -/
namespace Introspection.PQSB.Script
open Impl

/-- Item `l₁.length + k` of `l₁ ++ l₂` is item `k` of `l₂`. -/
private theorem getElem?_app (l₁ l₂ : Stack) {i : ℕ} (k : ℕ) (h : l₁.length + k = i) :
    (l₁ ++ l₂)[i]? = l₂[k]? := by
  rw [← h, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- `k` times `<d> ROLL`, the items `W1` ending at depth `d`: they go on top, in their order. -/
private theorem run_rolls {env : Env} {d : ℕ} (hd : d < 256 ^ 3) (U rest : Stack) (k : ℕ) :
    ∀ (pc : ℕ) (W1 W2 : Stack), W1.length = k → W2.length + U.length + W1.length = d + 1 →
      run env pc (List.replicate k [numOp d, .roll]).flatten (W2 ++ U ++ W1 ++ rest) =
        some (W1 ++ W2 ++ U ++ rest) := by
  induction k with
  | zero =>
    intro pc W1 W2 h1 _
    cases W1 with
    | nil => simp [run]
    | cons => simp at h1
  | succ k ih =>
    intro pc W1 W2 h1 h2
    obtain ⟨W1, x, rfl⟩ : ∃ W1' x, W1 = W1' ++ [x] := by
      rcases List.eq_nil_or_concat W1 with h | ⟨W1', y, h⟩
      · simp [h] at h1
      · exact ⟨W1', y, by simp [h]⟩
    simp only [List.length_append, List.length_singleton] at h1 h2
    have hl : (W2 ++ U ++ W1).length = d := by simp only [List.length_append]; omega
    have hs : W2 ++ U ++ (W1 ++ [x]) ++ rest = (W2 ++ U ++ W1) ++ x :: rest := by simp
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    rw [hs, run_cons, step_numOp, Option.bind_some, run_cons, step_roll_numOp hd,
      getElem?_app (W2 ++ U ++ W1) (x :: rest) 0 (by omega),
      List.eraseIdx_append_of_length_le hl.le, hl, Nat.sub_self, List.eraseIdx_cons_zero]
    simp only [List.getElem?_cons_zero, Option.map_eq_map, Option.map_some, Option.bind_some]
    rw [show x :: (W2 ++ U ++ W1 ++ rest) = (x :: W2) ++ U ++ W1 ++ rest by simp,
      ih (pc + 1 + 1) W1 (x :: W2) (by omega) (by simp only [List.length_cons]; omega)]
    simp

/-- `<n> CHECKMULTISIGVERIFY` with `n` keys then the count `n` again: the signatures are the
    top `n` items below, the dummy the next. -/
private theorem step_ms {env : Env} {pc n : ℕ} (hn : n < 256 ^ 3) (keys X : Stack)
    (hk : keys.length = n) {s' : Stack}
    (h : step env pc .checkMultiSigVerify (encode n :: (keys ++ encode n :: X)) = some s') :
    env.msOk pc (X.take n) keys = true ∧ n < X.length ∧ s' = X.drop (n + 1) := by
  subst hk
  rcases hX : X.drop keys.length with _ | ⟨d, rest⟩
  · simp [step, multisig, decode_encode_nat hn, hX] at h
  · have hl : keys.length < X.length := by
      have := congrArg List.length hX
      simp only [List.length_drop, List.length_cons] at this
      omega
    have hd : X.drop (keys.length + 1) = rest := by
      rw [← List.drop_drop, hX]
      rfl
    simp [step, multisig, decode_encode_nat hn, hX] at h
    split_ifs at h <;> simp at h
    exact ⟨h.1, hl, by simp [hd, h.2]⟩

/-- The tail on `U ++ W ++ B :: A :: T :: R` with `|U| = ζ + 1`, `|W| = t`: the multisig on
    the top `t + 2` items of `T :: U ++ ...` against `B, W, A`, and `|T| = D`. -/
private theorem ms_core {env : Env} {pc ζ t D : ℕ} (hsmall : ζ + t + 4 < 256 ^ 3) (hD : D ≤ 520)
    (U W R : Stack) (b a T : Bytes) (hU : U.length = ζ + 1) (hW : W.length = t) {s3 : Stack}
    (hrun : run env pc (msOpsG ζ t D) (U ++ W ++ b :: a :: T :: R) = some s3) :
    env.msOk (pc + (msOpsG ζ t D).length - 1) ((T :: (U ++ b :: a :: T :: R)).take (t + 2))
        (b :: W ++ [a]) = true ∧
      t + 1 < (U ++ b :: a :: T :: R).length ∧ T.val.length = D ∧
      s3 = (U ++ b :: a :: T :: R).drop (t + 2) := by
  have h3 : (256 : ℕ) ^ 3 = 16777216 := by norm_num
  have hT := T.2
  have hloop : ((List.replicate t [numOp (ζ + t + 3), Op.roll]).flatten).length = 2 * t := by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate]
    omega
  have hlen : (msOpsG ζ t D).length = 2 * t + 12 := by
    simp only [msOpsG, List.length_append, hloop, List.length_cons, List.length_nil]
    omega
  rw [hlen, show pc + (2 * t + 12) - 1 = pc + 8 + 2 * t + 3 by omega]
  simp only [msOpsG, List.cons_append, List.nil_append] at hrun
  -- `<ζ+t+3> PICK SIZE <D> EQUALVERIFY`: the copy of `T`, `|T| = D`
  have hrun := run_numOp_some hrun
  obtain ⟨s1, h1, hrun⟩ := run_cons_some hrun
  rw [step_pick_numOp (by omega),
    getElem?_app _ _ 2 (by simp only [List.length_append]; omega)] at h1
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_eq_map,
    Option.map_some, Option.some.injEq] at h1
  subst h1
  obtain ⟨s2, h2, hrun⟩ := run_cons_some hrun
  simp only [step, Option.some.injEq] at h2
  subst h2
  have hrun := run_numOp_some hrun
  obtain ⟨s4, h4, hrun⟩ := run_cons_some hrun
  simp only [step] at h4
  split_ifs at h4 with hTD
  simp only [Option.some.injEq] at h4
  subst h4
  have hTD' : T.val.length = D := by
    have := congrArg decode hTD
    rw [decode_encode_nat (by rw [h3]; omega), decode_encode_nat (by rw [h3]; omega)] at this
    exact_mod_cast Option.some.inj this
  -- `<t+2> <ζ+t+4> PICK`: the count, the copy of `A`
  have hrun := run_numOp_some hrun
  have hrun := run_numOp_some hrun
  obtain ⟨s7, h7, hrun⟩ := run_cons_some hrun
  rw [step_pick_numOp (by omega), List.getElem?_cons_succ, List.getElem?_cons_succ,
    getElem?_app _ _ 1 (by simp only [List.length_append]; omega)] at h7
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_eq_map,
    Option.map_some, Option.some.injEq] at h7
  subst h7
  -- the `t` rolls: `W` on top
  rw [run_append, show a :: encode ((t + 2 : ℕ) : ℤ) :: T :: (U ++ W ++ b :: a :: T :: R) =
      [] ++ (a :: encode ((t + 2 : ℕ) : ℤ) :: T :: U) ++ W ++ b :: a :: T :: R by simp,
    run_rolls (by omega) _ _ t _ W [] hW
      (by simp only [List.length_nil, List.length_cons]; omega),
    Option.bind_some, hloop] at hrun
  simp only [List.append_nil, List.cons_append, List.append_assoc] at hrun
  -- `<ζ+t+4> PICK`: the copy of `B`
  have hrun := run_numOp_some hrun
  obtain ⟨s8, h8, hrun⟩ := run_cons_some hrun
  rw [step_pick_numOp (by omega), getElem?_app W _ (ζ + 4) (by omega)] at h8
  simp only [List.getElem?_cons_succ] at h8
  rw [getElem?_app U _ 0 (by omega)] at h8
  simp only [List.getElem?_cons_zero, Option.map_eq_map, Option.map_some,
    Option.some.injEq] at h8
  subst h8
  -- `<t+2> CHECKMULTISIGVERIFY`
  have hrun := run_numOp_some hrun
  obtain ⟨s9, h9, hrun⟩ := run_cons_some hrun
  simp only [run, Option.some.injEq] at hrun
  rw [show b :: (W ++ a :: encode ((t + 2 : ℕ) : ℤ) :: T :: (U ++ b :: a :: T :: R)) =
      (b :: W ++ [a]) ++ encode ((t + 2 : ℕ) : ℤ) :: T :: (U ++ b :: a :: T :: R) by simp]
    at h9
  obtain ⟨hms, hlt, hs⟩ := step_ms (by omega) (b :: W ++ [a]) _ (by simp [hW]) h9
  refine ⟨?_, by simp only [List.length_cons] at hlt; omega, hTD', ?_⟩
  · convert hms using 2
  · rw [← hrun, hs, List.drop_succ_cons]

/-- A run of the tail copies item `ζ + t + 3`. -/
private theorem ms_length {env : Env} {pc ζ t D : ℕ} (hsmall : ζ + t + 4 < 256 ^ 3)
    {s s3 : Stack} (hrun : run env pc (msOpsG ζ t D) s = some s3) : ζ + t + 3 < s.length := by
  by_contra h
  simp only [msOpsG, List.cons_append] at hrun
  have hrun := run_numOp_some hrun
  obtain ⟨s1, h1, -⟩ := run_cons_some hrun
  rw [step_pick_numOp (by omega), List.getElem?_eq_none (by omega)] at h1
  simp at h1

/-- A stack of at least `t + 3` items: its top `t`, then three items. -/
private theorem split3 (V : Stack) (t : ℕ) (h : t + 3 ≤ V.length) :
    ∃ b a T R, V = V.take t ++ b :: a :: T :: R := by
  match hV : V.drop t with
  | b :: a :: T :: R => exact ⟨b, a, T, R, by rw [← hV, List.take_append_drop]⟩
  | [] | [_] | [_, _] =>
    have := congrArg List.length hV
    simp only [List.length_drop, List.length_cons, List.length_nil] at this
    omega

/-- The tail after honest selectors: the multisig passes on `T, Zs, σ` and `B, keys, A`, and
    leaves `X2` and `B, A, T, Σ`. -/
theorem ms_honest {env : Env} {pc ζ t D : ℕ} (hsmall : ζ + t + 4 < 256 ^ 3) (hD : D ≤ 520)
    (Zs X2 pubs R : Stack) (σ b a T sg : Bytes) (hZs : Zs.length = t)
    (hX2 : X2.length + t + 1 = ζ) (hpubs : pubs.length = t) {s3 : Stack}
    (hrun : run env pc (msOpsG ζ t D)
      (Zs ++ σ :: empty :: X2 ++ pubs ++ b :: a :: T :: sg :: R) = some s3) :
    env.msOk (pc + (msOpsG ζ t D).length - 1) (T :: Zs ++ [σ]) (b :: pubs ++ [a]) = true ∧
      T.val.length = D ∧ s3 = X2 ++ b :: a :: T :: sg :: R := by
  obtain ⟨hms, -, hTD, hs3⟩ := ms_core hsmall hD (Zs ++ σ :: empty :: X2) pubs (sg :: R) b a T
    (by simp only [List.length_append, List.length_cons]; omega) hpubs hrun
  subst hZs
  refine ⟨?_, hTD, ?_⟩
  · convert hms using 2
    simp [List.take_append]
  · rw [hs3]
    simp [List.drop_append]

/-- The tail fails when the top `t + 1` items hold one that is not strict DER. -/
theorem ms_doom {env : Env} (henv : CoreSig env) {pc ζ t D : ℕ} (hζ : t + 2 ≤ ζ)
    (hsmall : ζ + t + 4 < 256 ^ 3) (hD : D ≤ 520) {s s3 : Stack} (hbad : Doom t s)
    (hrun : run env pc (msOpsG ζ t D) s = some s3) : False := by
  have hl := ms_length hsmall hrun
  obtain ⟨b, a, T, R, hV⟩ := split3 (s.drop (ζ + 1)) t (by simp only [List.length_drop]; omega)
  have hs : s = s.take (ζ + 1) ++ (s.drop (ζ + 1)).take t ++ b :: a :: T :: R := by
    rw [List.append_assoc, ← hV, List.take_append_drop]
  rw [hs] at hrun
  obtain ⟨hms, -, -, -⟩ := ms_core hsmall hD _ _ R b a T
    (by simp only [List.length_take]; omega)
    (by simp only [List.length_take, List.length_drop]; omega) hrun
  obtain ⟨x, hx, hbad⟩ := hbad
  have hmem : x ∈ (T :: (s.take (ζ + 1) ++ b :: a :: T :: R)).take (t + 2) := by
    rw [List.take_succ_cons,
      List.take_append_of_le_length (by simp only [List.length_take]; omega),
      show (s.take (ζ + 1)).take (t + 1) = s.take (t + 1) by rw [List.take_take]; congr 1; omega]
    exact List.mem_cons_of_mem _ hx
  have hder := (henv.ms _ _ _ (by simp [List.length_take]; omega) hms).1 x hmem
  rw [hbad] at hder
  exact Bool.false_ne_true hder

/-- The tail fails when `Λ`, strict DER, is at depth `ζ + 1`. -/
theorem ms_shift {env : Env} (henv : CoreSig env) {pc ζ t D : ℕ} (ht : 1 ≤ t)
    (hsmall : ζ + t + 4 < 256 ^ 3) (hD : D ≤ 520) (A Bl : Stack) {s3 : Stack}
    (hA : A.length = ζ + 2) (hΛ : isStrictDer (A.getLastD empty).val = true)
    (hrun : run env pc (msOpsG ζ t D) (A ++ Bl) = some s3) : False := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hl := ms_length hsmall hrun
  obtain ⟨A, x, rfl⟩ : ∃ A' x, A = A' ++ [x] := by
    rcases List.eq_nil_or_concat A with h | ⟨A', y, h⟩
    · simp [h] at hA
    · exact ⟨A', y, by simp [h]⟩
  simp at hΛ
  simp only [List.length_append, List.length_singleton] at hA hl
  obtain ⟨b, a, T, R, hV⟩ := split3 (x :: Bl) (t + 1) (by simp only [List.length_cons]; omega)
  have hs : A ++ [x] ++ Bl = A ++ (x :: Bl).take (t + 1) ++ b :: a :: T :: R := by
    rw [List.append_assoc A ((x :: Bl).take (t + 1)), ← hV]
    simp
  rw [hs] at hrun
  obtain ⟨hms, hlt, -, -⟩ := ms_core hsmall hD A _ R b a T (by omega)
    (by simp only [List.length_take, List.length_cons]; omega) hrun
  have hkey := (henv.ms _ _ _ (by simp [List.length_take] at hlt ⊢; omega) hms).2 x (by simp)
  exact not_pubKey_of_der hΛ hkey

end Introspection.PQSB.Script
