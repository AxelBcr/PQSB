import Introspection.PQSB.ScriptLock

/-! An execution of a PQSB lock that does not fail contains a valid opening.

    * `segwit_opening` (PQSB-segwit with pins, and the Favilla KEY): the first position is
      pinned. It copies its index `w0`, the top witness item, rolls the item at that place to
      the top and compares it with HASH160 of the witness item `w2`. If the index names a
      commitment `C_{m+1}` (`m < n`), the comparison is an opening of entry `m` at depth 0.
      Otherwise the pool keeps all `n` commitments, the pin's index fetch at depth `n - 1`
      takes the deepest commitment `C_n`, and the next `OP_ROLL` fails: a commitment has 20
      bytes and a Script number at most 4. The pool rule for the other positions (the
      paper's counting argument) is not needed for this one opening.
    * `legacy_opening` (PQSB-legacy): repetition 0 runs its four checks on the top five items
      `cosig, A, T, B, S` and leaves `B, S`; its selection rolls the item at depth
      `min(mi, N0 - 1)` of its own `N0` scalar commitments, which the clamp keeps inside them,
      and compares it with SHA1 of `S`: an opening of a scalar entry of vector 0 at depth 0.

    Neither needs anything of `sigOk` or `msOk`, of the commitments beyond the length of
    `C_n`, of the final stack, or of the opcodes after these checks. -/
namespace Introspection.PQSB.Script

theorem run_cons_some {env : Env} {pc : ℕ} {o : Op} {ops : List Op} {s s' : Stack}
    (h : run env pc (o :: ops) s = some s') :
    ∃ s1, step env pc o s = some s1 ∧ run env (pc + 1) ops s1 = some s' :=
  Option.bind_eq_some_iff.mp h

theorem run_numOp_some {env : Env} {pc v : ℕ} {ops : List Op} {s s' : Stack}
    (h : run env pc (numOp v :: ops) s = some s') :
    run env (pc + 1) ops (encode v :: s) = some s' := by
  rwa [run_cons, step_numOp, Option.bind_some] at h

/-- A step that only pushes, or does nothing: the run goes on from that stack. -/
theorem run_step_eq {env : Env} {pc : ℕ} {o : Op} {ops : List Op} {s s1 s' : Stack}
    (hs : step env pc o s = some s1) (h : run env pc (o :: ops) s = some s') :
    run env (pc + 1) ops s1 = some s' := by
  rwa [run_cons, hs, Option.bind_some] at h

/-- An `OP_CHECKSIGVERIFY` that does not fail: its key is the top item, its signature the next,
    and the signature check at `pc` passes. -/
theorem step_checkSigVerify_ok {env : Env} {pc : ℕ} {s s' : Stack}
    (h : step env pc .checkSigVerify s = some s') :
    ∃ pub sig, s = pub :: sig :: s' ∧ env.sigOk pc sig pub = true := by
  match s, h with
  | pub :: sig :: r, h =>
    simp only [step] at h
    split_ifs at h with hs
    cases h
    exact ⟨pub, sig, rfl, hs⟩

theorem step_checkSigVerify_some {env : Env} {pc : ℕ} {s s' : Stack}
    (h : step env pc .checkSigVerify s = some s') : ∃ pub sig, s = pub :: sig :: s' := by
  obtain ⟨pub, sig, hs, -⟩ := step_checkSigVerify_ok h
  exact ⟨pub, sig, hs⟩

/-- `OP_OVER` that does not fail copies the second item. -/
theorem step_over_some {env : Env} {pc : ℕ} {s s' : Stack}
    (h : step env pc .over s = some s') :
    ∃ x y r, s = x :: y :: r ∧ s' = y :: x :: y :: r := by
  match s, h with
  | x :: y :: r, h =>
    simp only [step, Option.some.injEq] at h
    exact ⟨x, y, r, rfl, h.symm⟩

theorem step_equalVerify_some {env : Env} {pc : ℕ} {s s' : Stack}
    (h : step env pc .equalVerify s = some s') : ∃ a, s = a :: a :: s' := by
  match s, h with
  | b :: a :: r, h =>
    simp only [step] at h
    split_ifs at h with hab
    cases h
    exact ⟨a, by rw [hab]⟩

theorem step_pick3_some {env : Env} {pc : ℕ} {s s' : Stack}
    (h : step env pc .pick (encode ((3 : ℕ) : ℤ) :: s) = some s') :
    ∃ x0 x1 x2 x3 r, s = x0 :: x1 :: x2 :: x3 :: r ∧ s' = x3 :: s := by
  rw [step_pick_numOp (by norm_num)] at h
  match s, h with
  | x0 :: x1 :: x2 :: x3 :: r, h => exact ⟨x0, x1, x2, x3, r, rfl, (Option.some.inj h).symm⟩

/-! ## PQSB-segwit -/

/-- An execution of the PQSB-segwit lock with `c ≥ 1` pins that does not fail opens a
    commitment: the top witness item `w0` is a number `e < n` and HASH160 of the third item
    `w2` is `C_{e+1} = p e`. -/
theorem segwit_opening {n c : ℕ} (env : Env) (p : Fin n → Bytes) (pub : Bytes) (lims : List ℕ)
    (hc : 0 < c) (hh : 0 < lims.length) (hn : 0 < n) (hn3 : n + 3 < 256 ^ 3)
    (hp : 4 < (p ⟨n - 1, by omega⟩).val.length) (w : Stack) {s : Stack}
    (hrun : run env 0 (segwitLock p pub lims c) w = some s) :
    ∃ (e : Fin n) (w0 w1 w2 : Bytes) (r : Stack), w = w0 :: w1 :: w2 :: r ∧
      decode w0 = some (e : ℤ) ∧ hash160 env.H w2 = p e := by
  obtain ⟨rest, hl⟩ := segwitLock_eq p pub lims hc hh
  rw [hl, run_append, run_pushes, Option.bind_some] at hrun
  simp only [List.cons_append, List.nil_append] at hrun
  have hlen : (List.ofFn p).length = n := List.length_ofFn
  -- `<n> OP_PICK`: a copy of the top witness item
  have hrun := run_numOp_some hrun
  obtain ⟨s2, h2, hrun⟩ := run_cons_some hrun
  rw [step_pick_numOp (by omega), List.getElem?_append_right (by omega), hlen,
    Nat.sub_self] at h2
  rcases w with _ | ⟨w0, w'⟩
  · simp at h2
  simp only [List.getElem?_cons_zero, Option.map_eq_map, Option.map_some,
    Option.some.injEq] at h2
  subst h2
  -- `OP_ROLL`: the item at depth `m = w0`
  obtain ⟨s3, h3, hrun⟩ := run_cons_some hrun
  simp only [step] at h3
  obtain ⟨z, hz, h3⟩ := Option.bind_eq_some_iff.mp h3
  split_ifs at h3 with hneg
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h3
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = m := ⟨z.toNat, by omega⟩
  simp only [Int.toNat_natCast] at hy hrun
  by_cases hm : m < n
  · -- the commitment `p m`, then `<n + 2> OP_PICK OP_HASH160 OP_EQUALVERIFY` on `w2`
    rw [List.getElem?_append_left (by omega), List.getElem?_ofFn, dite_eq_left hm,
      Option.some.injEq] at hy
    subst hy
    rw [List.eraseIdx_append_of_lt_length (by omega)] at hrun
    have hrun := run_numOp_some hrun
    obtain ⟨s5, h5, hrun⟩ := run_cons_some hrun
    have hle : ((List.ofFn p).eraseIdx m).length = n - 1 := by
      rw [List.length_eraseIdx_of_lt (by omega), hlen]
    rw [step_pick_numOp (by omega), List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), hle, show n + 1 - (n - 1) = 2 by omega] at h5
    rcases w' with _ | ⟨w1, _ | ⟨w2, r⟩⟩
    · simp at h5
    · simp at h5
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_eq_map,
      Option.map_some, Option.some.injEq] at h5
    subst h5
    obtain ⟨s6, h6, hrun⟩ := run_cons_some hrun
    simp only [step, Option.some.injEq] at h6
    subst h6
    obtain ⟨s7, h7, -⟩ := run_cons_some hrun
    simp only [step] at h7
    split_ifs at h7 with heq
    exact ⟨⟨m, hm⟩, w0, w1, w2, r, rfl, hz, heq.symm⟩
  · -- a witness item: the pool keeps `C_n`, which the pin's index fetch then takes
    exfalso
    rw [List.getElem?_append_right (by omega)] at hy
    rw [List.eraseIdx_append_of_length_le (by omega)] at hrun
    have hrun := run_numOp_some hrun
    obtain ⟨s5, h5, hrun⟩ := run_cons_some hrun
    rw [step_pick_numOp (by omega)] at h5
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h5
    obtain ⟨s6, h6, hrun⟩ := run_cons_some hrun
    simp only [step, Option.some.injEq] at h6
    subst h6
    obtain ⟨s7, h7, hrun⟩ := run_cons_some hrun
    simp only [step] at h7
    split_ifs at h7
    simp only [Option.some.injEq] at h7
    subst h7
    have hrun := run_numOp_some hrun
    obtain ⟨s9, h9, hrun⟩ := run_cons_some hrun
    rw [step_roll_numOp (by omega), List.getElem?_append_left (by omega), List.getElem?_ofFn,
      dite_eq_left (by omega)] at h9
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h9
    subst h9
    obtain ⟨s10, h10, -⟩ := run_cons_some hrun
    simp [step, decode_of_four_lt hp] at h10

/-! ## PQSB-legacy -/

/-- Repetition 0's checks leave `B, S` of the top five items `cosig, A, T, B, S`, and keep the
    values of the checks: the item count and the length of `T` as equal encodings, and the
    five signature checks at 4, 8, 15, 17, 19 (`pc` added). -/
theorem legacy_checks_full {env : Env} {pc items D0 : ℕ} {pub : Bytes} {w s : Stack}
    (h : run env pc [.depth, numOp items, .equalVerify, .push pub, .checkSigVerify,
      numOp 3, .pick, .over, .checkSigVerify, .over, .size, numOp D0, .equalVerify,
      numOp 3, .pick, .checkSigVerify, .codeSep, .checkSigVerify, .twoDup, .checkSigVerify] w =
      some s) :
    ∃ (c a t b σ : Bytes) (r : Stack), w = c :: a :: t :: b :: σ :: r ∧ s = b :: σ :: r ∧
      encode (w.length : ℤ) = encode (items : ℤ) ∧ env.sigOk (pc + 4) c pub = true ∧
      env.sigOk (pc + 8) σ a = true ∧ encode (t.val.length : ℤ) = encode (D0 : ℤ) ∧
      env.sigOk (pc + 15) t b = true ∧ env.sigOk (pc + 17) t a = true ∧
      env.sigOk (pc + 19) σ b = true := by
  -- `OP_DEPTH <items> OP_EQUALVERIFY`
  have r1 := run_numOp_some (run_step_eq rfl h)
  obtain ⟨_, e1, r2⟩ := run_cons_some r1
  obtain ⟨_, e1⟩ := step_equalVerify_some e1
  simp only [List.cons.injEq] at e1
  obtain ⟨e1a, e1b, rfl⟩ := e1
  -- the co-signature
  obtain ⟨_, e2, r3⟩ := run_cons_some (run_step_eq rfl r2)
  obtain ⟨_, c, e2, hc⟩ := step_checkSigVerify_ok e2
  simp only [List.cons.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  -- `3 OP_PICK OP_OVER OP_CHECKSIGVERIFY`: `(S, A)`
  obtain ⟨_, e3, r4⟩ := run_cons_some (run_numOp_some r3)
  obtain ⟨a, t, b, σ, r, rfl, rfl⟩ := step_pick3_some e3
  obtain ⟨_, e4, r5⟩ := run_cons_some (run_step_eq rfl r4)
  obtain ⟨_, _, e4, ha⟩ := step_checkSigVerify_ok e4
  simp only [List.cons.injEq] at e4
  obtain ⟨rfl, rfl, rfl⟩ := e4
  -- `OP_OVER OP_SIZE <D0> OP_EQUALVERIFY`
  have r6 := run_numOp_some (run_step_eq rfl (run_step_eq rfl r5))
  obtain ⟨_, e5, r7⟩ := run_cons_some r6
  obtain ⟨_, e5⟩ := step_equalVerify_some e5
  simp only [List.cons.injEq] at e5
  obtain ⟨e5a, e5b, rfl⟩ := e5
  -- `3 OP_PICK OP_CHECKSIGVERIFY`: `(T, B)`
  obtain ⟨_, e6, r8⟩ := run_cons_some (run_numOp_some r7)
  obtain ⟨_, _, _, _, _, hs6, rfl⟩ := step_pick3_some e6
  simp only [List.cons.injEq] at hs6
  obtain ⟨-, -, -, rfl, -⟩ := hs6
  obtain ⟨_, e7, r9⟩ := run_cons_some r8
  obtain ⟨_, _, e7, hb⟩ := step_checkSigVerify_ok e7
  simp only [List.cons.injEq] at e7
  obtain ⟨rfl, rfl, rfl⟩ := e7
  -- `OP_CODESEPARATOR OP_CHECKSIGVERIFY`: `(T, A)`; `OP_2DUP OP_CHECKSIGVERIFY`: `(S, B)`
  obtain ⟨_, e8, r10⟩ := run_cons_some (run_step_eq rfl r9)
  obtain ⟨_, _, e8, hta⟩ := step_checkSigVerify_ok e8
  simp only [List.cons.injEq] at e8
  obtain ⟨rfl, rfl, rfl⟩ := e8
  obtain ⟨_, e9, r11⟩ := run_cons_some (run_step_eq rfl r10)
  obtain ⟨_, _, e9, hbs⟩ := step_checkSigVerify_ok e9
  simp only [List.cons.injEq] at e9
  obtain ⟨rfl, rfl, rfl⟩ := e9
  exact ⟨_, _, _, _, _, _, rfl, (Option.some.inj r11).symm, e1b.trans e1a.symm, hc, ha,
    e5b.trans e5a.symm, hb, hta, hbs⟩

/-- Repetition 0's checks leave `B, S` of the top five items `cosig, A, T, B, S`. -/
theorem legacy_checks {env : Env} {pc items D0 : ℕ} {pub : Bytes} {w s : Stack}
    (h : run env pc [.depth, numOp items, .equalVerify, .push pub, .checkSigVerify,
      numOp 3, .pick, .over, .checkSigVerify, .over, .size, numOp D0, .equalVerify,
      numOp 3, .pick, .checkSigVerify, .codeSep, .checkSigVerify, .twoDup, .checkSigVerify] w =
      some s) :
    ∃ (c a t b σ : Bytes) (r : Stack), w = c :: a :: t :: b :: σ :: r ∧ s = b :: σ :: r := by
  obtain ⟨c, a, t, b, σ, r, hw, hs, -⟩ := legacy_checks_full h
  exact ⟨c, a, t, b, σ, r, hw, hs⟩

/-- The selection of slot 0, `<N0 + 2> OP_ROLL <N0 - 1> OP_MIN OP_ROLL <N0 + 1> OP_PICK OP_SHA1
    OP_EQUALVERIFY` on `P0, B0, Σ0, mi, ..`, followed by any opcodes `rest`, which then run
    on `P0` without `P0 j` above `B0, Σ0, ..`: `mi` is a number `z ≥ 0`, `j = min(z, N0 - 1)`,
    and SHA1 of `Σ0` is `P0 j`. -/
theorem legacy_select {N0 : ℕ} (env : Env) (P0 : Fin N0 → Bytes) (hN0 : 0 < N0)
    (hN : N0 + 2 < 256 ^ 3) {pc : ℕ} {b σ : Bytes} {r1 s : Stack} (rest : List Op)
    (hrun : run env pc ([numOp (N0 + 2), .roll, numOp (N0 - 1), .min, .roll, numOp (N0 + 1),
      .pick, .sha1, .equalVerify] ++ rest) (List.ofFn P0 ++ b :: σ :: r1) = some s) :
    ∃ (mi : Bytes) (r : Stack) (z : ℤ) (j : Fin N0), r1 = mi :: r ∧ decode mi = some z ∧
      0 ≤ z ∧ (j : ℤ) = min z ((N0 - 1 : ℕ) : ℤ) ∧ sha1 env.H σ = P0 j ∧
      run env (pc + 9) rest ((List.ofFn P0).eraseIdx j ++ b :: σ :: r) = some s := by
  simp only [List.cons_append, List.nil_append] at hrun
  have hlen : (List.ofFn P0).length = N0 := List.length_ofFn
  -- `<N0 + 2> OP_ROLL`: the index `mi`
  have hrun := run_numOp_some hrun
  obtain ⟨s2, h2, hrun⟩ := run_cons_some hrun
  rw [step_roll_numOp (by omega), List.getElem?_append_right (by omega), hlen,
    show N0 + 2 - N0 = 2 by omega] at h2
  rcases r1 with _ | ⟨mi, r⟩
  · simp at h2
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_eq_map,
    Option.map_some, Option.some.injEq] at h2
  subst h2
  rw [List.eraseIdx_append_of_length_le (by omega), hlen, show N0 + 2 - N0 = 2 by omega] at hrun
  rw [show (b :: σ :: mi :: r).eraseIdx 2 = b :: σ :: r from rfl] at hrun
  -- `<N0 - 1> OP_MIN`
  have hrun := run_numOp_some hrun
  obtain ⟨s3, h3, hrun⟩ := run_cons_some hrun
  simp only [step, decode_encode_nat (show N0 - 1 < 256 ^ 3 by omega)] at h3
  obtain ⟨z, hz, h3⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨_, h3', h3⟩ := Option.bind_eq_some_iff.mp h3
  cases h3'
  cases h3
  -- `OP_ROLL`: the commitment at depth `min(z, N0 - 1)`
  obtain ⟨s4, h4, hrun⟩ := run_cons_some hrun
  simp only [step] at h4
  obtain ⟨v, hv, h4⟩ := Option.bind_eq_some_iff.mp h4
  have hv' := decode_encode hv
  split_ifs at h4 with hneg
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h4
  have hj : v.toNat < N0 := by omega
  rw [List.getElem?_append_left (by omega), List.getElem?_ofFn, dite_eq_left hj,
    Option.some.injEq] at hy
  subst hy
  rw [List.eraseIdx_append_of_lt_length (by omega)] at hrun
  -- `<N0 + 1> OP_PICK OP_SHA1 OP_EQUALVERIFY` on `σ`
  have hrun := run_numOp_some hrun
  obtain ⟨s5, h5, hrun⟩ := run_cons_some hrun
  have hle : ((List.ofFn P0).eraseIdx v.toNat).length = N0 - 1 := by
    rw [List.length_eraseIdx_of_lt (by omega), hlen]
  rw [step_pick_numOp (by omega), List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), hle, show N0 - (N0 - 1) = 1 by omega] at h5
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_eq_map,
    Option.map_some, Option.some.injEq] at h5
  subst h5
  obtain ⟨s6, h6, hrun⟩ := run_cons_some hrun
  simp only [step, Option.some.injEq] at h6
  subst h6
  obtain ⟨s7, h7, hrun⟩ := run_cons_some hrun
  simp only [step] at h7
  split_ifs at h7 with heq
  obtain rfl := Option.some.inj h7
  exact ⟨mi, r, z, ⟨v.toNat, hj⟩, rfl, hz, by omega, by simp; omega, heq.symm, hrun⟩

/-- An execution of the PQSB-legacy lock (any opcodes after repetition 0's selection) that
    does not fail opens a scalar commitment of vector 0: the sixth item `mi` is a number `z`,
    `j = min(z, N0 - 1)`, and SHA1 of the fifth item `σ` is `P0 j`. -/
theorem legacy_opening {N0 : ℕ} (env : Env) (items D0 : ℕ) (pub : Bytes) (P0 : Fin N0 → Bytes)
    (hN0 : 0 < N0) (hN : N0 + 2 < 256 ^ 3) (rest : List Op) (w : Stack) {s : Stack}
    (hrun : run env 0 (legacyPrefix items D0 pub P0 ++ rest) w = some s) :
    ∃ (c a t b σ mi : Bytes) (r : Stack) (z : ℤ) (j : Fin N0),
      w = c :: a :: t :: b :: σ :: mi :: r ∧ decode mi = some z ∧
      (j : ℤ) = min z ((N0 - 1 : ℕ) : ℤ) ∧ sha1 env.H σ = P0 j := by
  unfold legacyPrefix at hrun
  rw [List.append_assoc, List.append_assoc, run_append] at hrun
  obtain ⟨s1, h1, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨c, a, t, b, σ, r1, rfl, rfl⟩ := legacy_checks h1
  rw [run_append, run_pushes, Option.bind_some] at hrun
  obtain ⟨mi, r, z, j, rfl, hz, -, hj, hsha, -⟩ := legacy_select env P0 hN0 hN rest hrun
  exact ⟨c, a, t, b, σ, mi, r, z, j, rfl, hz, hj, hsha⟩

end Introspection.PQSB.Script
