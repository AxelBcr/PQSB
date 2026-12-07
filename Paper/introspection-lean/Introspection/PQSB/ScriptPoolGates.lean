import Introspection.PQSB.ScriptPoolBasic

/-! The drops and the gates of `segwitLock`.

    * `deficit_fails` (paper, Appendix `app:script`, "Selection and opening checks"): if more
      commitments are left than the drops remove, a commitment is on top after them. The first
      gate takes it as its key `B`, and its second `OP_CHECKSIGVERIFY` checks a signature under
      it. A commitment has 20 bytes, and Core's signature check is false under a key that is
      not 33 or 65 bytes long (`KeyLen`), so the run fails.
    * `gates_ok`: the gates on the items `B, Σ, A, T` of each position, then the ordinary
      signature: every gate's four signature checks and length check pass (`GateOk`), and so
      does the final `<pub> OP_CHECKSIG`, when the run accepts. The gate of a position is
      `OP_OVER 3 OP_PICK OP_CHECKSIGVERIFY 3 OP_PICK OP_SIZE <D> OP_EQUALVERIFY OP_OVER
      OP_CHECKSIGVERIFY OP_CODESEPARATOR OP_CHECKSIGVERIFY OP_CHECKSIGVERIFY` (`segwitGate`,
      `p2wsh.script_of` lines 192-195): `Σ` under `A`, `T` of length `D`, `T` under `B`,
      `Σ` under `B`, `T` under `A`. -/
namespace Introspection.PQSB.Script

/-! ## One gate -/

/-- `OP_CHECKSIGVERIFY` that does not fail: its key is the top item, its signature the next. -/
private theorem step_checkSigVerify_ok {env : Env} {pc : ℕ} {s s' : Stack}
    (h : step env pc .checkSigVerify s = some s') :
    ∃ pub sig, s = pub :: sig :: s' ∧ env.sigOk pc sig pub = true := by
  match s, h with
  | pub :: sig :: r, h =>
    simp only [step] at h
    split_ifs at h with hs
    cases h
    exact ⟨pub, sig, rfl, hs⟩

/-- `OP_OVER` that does not fail copies the second item. -/
private theorem step_over_some {env : Env} {pc : ℕ} {s s' : Stack}
    (h : step env pc .over s = some s') :
    ∃ x y r, s = x :: y :: r ∧ s' = y :: x :: y :: r := by
  match s, h with
  | x :: y :: r, h =>
    simp only [step, Option.some.injEq] at h
    exact ⟨x, y, r, rfl, h.symm⟩

/-- A gate that does not fail runs on a stack `B, Σ, A, T, ...`: its four signature checks and
    its length check pass, and the run goes on from the stack under the four items. -/
private theorem run_gate {env : Env} {pc lim : ℕ} {tail : List Op} {s0 s : Stack}
    (h : run env pc (segwitGate lim ++ tail) s0 = some s) :
    ∃ b σ a t rest, s0 = b :: σ :: a :: t :: rest ∧ GateOk env pc lim b σ a t ∧
      run env (pc + 14) tail rest = some s := by
  simp only [segwitGate, List.cons_append, List.nil_append] at h
  -- `OP_OVER 3 OP_PICK OP_CHECKSIGVERIFY`: `Σ` under `A`
  obtain ⟨_, e1, h⟩ := run_cons_some h
  obtain ⟨b, σ, r1, rfl, rfl⟩ := step_over_some e1
  obtain ⟨_, e2, h⟩ := run_cons_some (run_numOp_some h)
  obtain ⟨x0, x1, x2, a, r2, hr, rfl⟩ := step_pick3_some e2
  simp only [List.cons.injEq] at hr
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
  obtain ⟨_, e3, h⟩ := run_cons_some h
  obtain ⟨pub3, sig3, hs3, hσa⟩ := step_checkSigVerify_ok e3
  simp only [List.cons.injEq] at hs3
  obtain ⟨rfl, rfl, rfl⟩ := hs3
  -- `3 OP_PICK OP_SIZE <lim> OP_EQUALVERIFY`: `T` has `lim` bytes
  obtain ⟨_, e4, h⟩ := run_cons_some (run_numOp_some h)
  obtain ⟨y0, y1, y2, t, r3, hr', rfl⟩ := step_pick3_some e4
  simp only [List.cons.injEq] at hr'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'
  have h := run_numOp_some (run_step_eq rfl h)
  obtain ⟨_, e5, h⟩ := run_cons_some h
  obtain ⟨v, hv⟩ := step_equalVerify_some e5
  simp only [List.cons.injEq] at hv
  obtain ⟨rfl, hv2, rfl⟩ := hv
  have hl : t.val.length = lim := by
    have h1 := decode_encode_nat (m := t.val.length) (lt_of_le_of_lt t.property (by norm_num))
    rw [hv2] at h1
    exact_mod_cast decode_encode h1
  -- `OP_OVER OP_CHECKSIGVERIFY`: `T` under `B`
  obtain ⟨_, e7, h⟩ := run_cons_some (run_step_eq rfl h)
  obtain ⟨pub7, sig7, hs7, hTB⟩ := step_checkSigVerify_ok e7
  simp only [List.cons.injEq] at hs7
  obtain ⟨rfl, rfl, rfl⟩ := hs7
  -- `OP_CODESEPARATOR OP_CHECKSIGVERIFY OP_CHECKSIGVERIFY`: `Σ` under `B`, `T` under `A`
  obtain ⟨_, e8, h⟩ := run_cons_some (run_step_eq rfl h)
  obtain ⟨pub8, sig8, hs8, hσB⟩ := step_checkSigVerify_ok e8
  simp only [List.cons.injEq] at hs8
  obtain ⟨rfl, rfl, rfl⟩ := hs8
  obtain ⟨_, e9, h⟩ := run_cons_some h
  obtain ⟨pub9, sig9, hs9, hTA⟩ := step_checkSigVerify_ok e9
  simp only [List.cons.injEq] at hs9
  obtain ⟨rfl, rfl, rfl⟩ := hs9
  exact ⟨b, σ, a, t, r3, rfl, ⟨hσa, hl, hTB, hσB, hTA⟩, h⟩

/-! ## The slices -/

/-- The drops of `m` items, then a gate, on a stack whose top `m + 1` or more items are
    commitments: the run fails. The gate's second `OP_CHECKSIGVERIFY` takes the commitment
    left on top as its key.

    Proof: `run_drops` gives `(pool.drop m).map p ++ rest`, whose top is a commitment `p e`.
    A gate that does not fail runs on four items `B, Σ, A, T` (`run_gate`), so `B = p e`, and
    its second check passes under the key `p e` of 20 bytes, which `hkey` refuses. -/
theorem deficit_fails {n : ℕ} (env : Env) (hkey : KeyLen env.sigOk) (p : Fin n → Bytes)
    (hp : ∀ e, (p e).val.length = 20) (m lim : ℕ) (tail : List Op) (pc : ℕ)
    (pool : List (Fin n)) (rest : Stack) (hm : m < pool.length) :
    run env pc (List.replicate (m / 2) .twoDrop ++ List.replicate (m % 2) .drop ++
      (segwitGate lim ++ tail)) (pool.map p ++ rest) = none := by
  rw [run_append, run_drops env pc m _ (by simp only [List.length_append, List.length_map]; omega),
    Option.bind_some]
  cases hpool : pool.drop m with
  | nil => simp at hpool; omega
  | cons e pool' =>
    rw [List.drop_append_of_le_length (by simp only [List.length_map]; omega), ← List.map_drop,
      hpool, List.map_cons, List.cons_append]
    by_contra hne
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨b', σ', a', t', r', hs0, hg, -⟩ := run_gate hs
    have hb : p e = b' := (List.cons.inj hs0).1
    have h33 := hkey _ _ _ hg.2.2.1
    have h20 := hp e
    rw [← hb] at h33
    omega

/-- The gates on the items `b i, σ i, a i, t i` of the positions `i < h`, then
    `<pub> OP_CHECKSIG` on the signature `sig`, accept: every gate's checks pass, the final
    signature check passes, and nothing was left under `sig`.

    Proof: induction on `lims`, with the start `pc` and the items shifted by one position for
    the gates after the first. One gate is `run_gate`. The end is `OP_CHECKSIG` on `sig`: its
    result `boolItem _` is a true item only if the check passes, and the stack is then `rest`
    under it. -/
theorem gates_ok {env : Env} {pc : ℕ} (lims : List ℕ) (b σ a t : ℕ → Bytes) (pub sig : Bytes)
    (rest : Stack) {x : Bytes}
    (hrun : run env pc (lims.flatMap segwitGate ++ [.push pub, .checkSig])
      ((List.range lims.length).flatMap (fun i => [b i, σ i, a i, t i]) ++ sig :: rest) =
        some [x])
    (hx : castToBool x = true) :
    (∀ i (hi : i < lims.length), GateOk env (pc + 14 * i) lims[i] (b i) (σ i) (a i) (t i)) ∧
      env.sigOk (pc + 14 * lims.length + 1) sig pub = true ∧ rest = [] := by
  induction lims generalizing pc b σ a t with
  | nil =>
    simp only [List.flatMap_nil, List.length_nil, List.range_zero, List.nil_append] at hrun
    simp only [run, step, Option.bind_some, Option.some.injEq, List.cons.injEq] at hrun
    obtain ⟨hb, rfl⟩ := hrun
    subst hb
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ?_, rfl⟩
    have hs : env.sigOk (pc + 1) sig pub = true := by
      cases h : env.sigOk (pc + 1) sig pub
      · rw [h] at hx
        exact absurd hx (by decide)
      · rfl
    simpa using hs
  | cons lim lims ih =>
    rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map] at hrun
    simp only [List.cons_append, List.nil_append, List.append_assoc] at hrun
    obtain ⟨b', σ', a', t', r, hs, hg, hrun⟩ := run_gate hrun
    simp only [List.cons.injEq] at hs
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
    obtain ⟨ih1, ih2, ih3⟩ := ih (pc := pc + 14) (fun i => b (i + 1)) (fun i => σ (i + 1))
      (fun i => a (i + 1)) (fun i => t (i + 1)) hrun
    refine ⟨fun i hi => ?_, ?_, ih3⟩
    · rcases i with _ | i
      · exact hg
      · rw [show pc + 14 * (i + 1) = pc + 14 + 14 * i by ring]
        exact ih1 i (by simp only [List.length_cons] at hi; omega)
    · rw [List.length_cons, show pc + 14 * (lims.length + 1) + 1 = pc + 14 + 14 * lims.length + 1
        by ring]
      exact ih2

end Introspection.PQSB.Script
