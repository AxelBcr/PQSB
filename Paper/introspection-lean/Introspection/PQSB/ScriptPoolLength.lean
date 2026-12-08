import Introspection.PQSB.ScriptPoolBasic

/-! The length of the witness of a PQSB-segwit run.

    Every opcode of `segwitLock` changes the length of the stack by a fixed amount when it does
    not fail (no `OP_CHECKMULTISIG`, whose change depends on its counts, occurs): `+n` for the
    pushes, `-4` for a pinned position (its index, its tag and two commitments), `-2` for a free
    one (its index and one commitment), `-(n - h - c)` for the drops, `-4` for a gate and `0`
    for the final `<pub> OP_CHECKSIG`. So a run that does not fail ends with `5h + c` items
    fewer than its witness has, whatever the witness holds (`segwit_length`). With the single
    item that P2WSH requires at the end, the witness has `5h + c + 1` items (paper, Appendix
    `app:script`, "Selection and opening checks", last paragraph). -/
namespace Introspection.PQSB.Script

/-! ## The change of the stack length of an opcode, and of a run -/

/-- The change that an opcode makes to the number of stack items when it does not fail
    (`step_length`). `OP_CHECKMULTISIG(VERIFY)` has none, its change depends on its counts: its
    entry is unused and `Op.Fixed` excludes it. -/
def Op.delta : Op → ℤ
  | .push _ | .small _ | .depth | .dup | .over | .size => 1
  | .twoDup => 2
  | .threeDup => 3
  | .pick | .sha1 | .sha256 | .ripemd160 | .hash160 | .codeSep | .abs => 0
  | .drop | .roll | .min | .add | .sub | .equal | .verify | .checkSig => -1
  | .twoDrop | .equalVerify | .checkSigVerify => -2
  | .checkMultiSig | .checkMultiSigVerify => 0

/-- The opcodes whose change of the stack length is fixed: all but `OP_CHECKMULTISIG(VERIFY)`. -/
def Op.Fixed (o : Op) : Prop := o ≠ .checkMultiSig ∧ o ≠ .checkMultiSigVerify

/-- An opcode that does not fail changes the stack length by its `Op.delta`. -/
theorem step_length {env : Env} {pc : ℕ} {o : Op} {s s' : Stack} (ho : o.Fixed)
    (h : step env pc o s = some s') : (s'.length : ℤ) = s.length + o.delta := by
  obtain ⟨h1, h2⟩ := ho
  cases o with
  | checkMultiSig => exact absurd rfl h1
  | checkMultiSigVerify => exact absurd rfl h2
  | pick =>
    rcases s with _ | ⟨x, s⟩
    · simp [step] at h
    · simp only [step] at h
      obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.length_cons, Op.delta]
      omega
  | roll =>
    rcases s with _ | ⟨x, s⟩
    · simp [step] at h
    · simp only [step] at h
      obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hy
      simp only [List.length_cons, List.length_eraseIdx_of_lt hl, Op.delta]
      omega
  | min | add | sub =>
    rcases s with _ | ⟨b, _ | ⟨a, s⟩⟩
    · simp [step] at h
    · simp [step] at h
    · simp only [step] at h
      obtain ⟨a', -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      simp only [List.length_cons, Op.delta]
      omega
  | abs =>
    rcases s with _ | ⟨x, s⟩
    · simp [step] at h
    · simp only [step] at h
      obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      simp only [List.length_cons, Op.delta]
      omega
  | threeDup =>
    rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, s⟩⟩⟩ <;> simp [step] at h
    subst h
    simp only [List.length_cons, Op.delta]
    omega
  | verify =>
    rcases s with _ | ⟨x, s⟩
    · simp [step] at h
    · simp only [step] at h
      split_ifs at h
      obtain rfl := Option.some.inj h
      simp only [List.length_cons, Op.delta]
      omega
  | equalVerify | checkSigVerify =>
    rcases s with _ | ⟨b, _ | ⟨a, s⟩⟩
    · simp [step] at h
    · simp [step] at h
    · simp only [step] at h
      split_ifs at h
      obtain rfl := Option.some.inj h
      simp only [List.length_cons, Op.delta]
      omega
  | _ =>
    rcases s with _ | ⟨x, _ | ⟨y, s⟩⟩ <;> simp [step] at h <;> subst h <;>
      simp only [List.length_cons, List.length_nil, Op.delta] <;> omega

/-- A run that does not fail changes the stack length by the sum of the changes of its
    opcodes. -/
theorem run_length {env : Env} {ops : List Op} (hm : ∀ o ∈ ops, o.Fixed) :
    ∀ {pc : ℕ} {s s' : Stack}, run env pc ops s = some s' →
      (s'.length : ℤ) = s.length + (ops.map Op.delta).sum := by
  induction ops with
  | nil =>
    intro pc s s' h
    simp only [run, Option.some.injEq] at h
    subst h
    simp
  | cons o ops ih =>
    intro pc s s' h
    obtain ⟨s1, h1, h2⟩ := run_cons_some h
    have e1 := step_length (hm o (by simp)) h1
    have e2 := ih (fun o' ho' => hm o' (by simp [ho'])) h2
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ## The opcodes of `segwitLock` -/

theorem numOp_delta (v : ℕ) : (numOp v).delta = 1 := by
  unfold numOp
  split_ifs <;> rfl

theorem numOp_ne_checkMultiSig (v : ℕ) : numOp v ≠ .checkMultiSig := by
  unfold numOp
  split_ifs <;> simp

theorem numOp_ne_checkMultiSigVerify (v : ℕ) : numOp v ≠ .checkMultiSigVerify := by
  unfold numOp
  split_ifs <;> simp

/-- A position changes the stack length by `-4` if it is pinned and `-2` if it is not. -/
private theorem segwitPos_delta (n c j : ℕ) :
    ((segwitPos n c j).map Op.delta).sum = if j < c then -4 else -2 := by
  unfold segwitPos
  split_ifs <;> simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, numOp_delta] <;> simp [Op.delta]

private theorem positions_delta (n c : ℕ) : ∀ h : ℕ,
    (((List.range h).flatMap (segwitPos n c)).map Op.delta).sum =
      -2 * (h : ℤ) - 2 * ((min h c : ℕ) : ℤ)
  | 0 => by simp
  | h + 1 => by
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append,
      positions_delta n c h, List.flatMap_singleton, segwitPos_delta]
    split_ifs <;> omega

private theorem segwitGate_delta (lim : ℕ) : ((segwitGate lim).map Op.delta).sum = -4 := by
  simp only [segwitGate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, numOp_delta]
  simp [Op.delta]

theorem gates_delta (lims : List ℕ) :
    ((lims.flatMap segwitGate).map Op.delta).sum = -4 * (lims.length : ℤ) := by
  induction lims with
  | nil => simp
  | cons l lims ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, segwitGate_delta, ih]
    simp only [List.length_cons]
    omega

theorem pushes_delta (l : List Bytes) : ((pushes l).map Op.delta).sum = l.length := by
  simp [pushes, Function.comp_def, Op.delta]

theorem replicate_delta (k : ℕ) (o : Op) :
    ((List.replicate k o).map Op.delta).sum = k * o.delta := by
  simp [List.map_replicate]

/-- The pushes, the positions, the drops, the gates and the final `OP_CHECKSIG` change the
    stack length by `n`, `-2h - 2c`, `-(n - h - c)`, `-4h` and `0`: `-(5h + c)` in all. -/
private theorem segwitLock_delta {n c : ℕ} (p : Fin n → Bytes) (pub : Bytes) (lims : List ℕ)
    (hc : c ≤ lims.length) (hn : lims.length + c ≤ n) :
    ((segwitLock p pub lims c).map Op.delta).sum = -((5 * lims.length + c : ℕ) : ℤ) := by
  simp only [segwitLock, List.map_append, List.sum_append, pushes_delta, positions_delta,
    gates_delta, replicate_delta, List.length_ofFn, Op.delta, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-- `segwitLock` has no `OP_CHECKMULTISIG(VERIFY)`. -/
private theorem segwitPos_fixed (n c j : ℕ) : ∀ o ∈ segwitPos n c j, o.Fixed := by
  unfold segwitPos
  split_ifs <;> simp [Op.Fixed, numOp_ne_checkMultiSig, numOp_ne_checkMultiSigVerify]

theorem segwitGate_fixed (lim : ℕ) : ∀ o ∈ segwitGate lim, o.Fixed := by
  simp [segwitGate, Op.Fixed, numOp_ne_checkMultiSig, numOp_ne_checkMultiSigVerify]

private theorem segwitLock_fixed {n c : ℕ} (p : Fin n → Bytes) (pub : Bytes) (lims : List ℕ) :
    ∀ o ∈ segwitLock p pub lims c, o.Fixed := by
  intro o ho
  simp only [segwitLock, List.mem_append, List.mem_flatMap, List.mem_replicate, pushes,
    List.mem_map] at ho
  rcases ho with ((((ho | ⟨j, -, ho⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨l, -, ho⟩) | ho
  · obtain ⟨b, -, rfl⟩ := ho
    simp [Op.Fixed]
  · exact segwitPos_fixed n c j o ho
  · simp [Op.Fixed]
  · simp [Op.Fixed]
  · exact segwitGate_fixed l o ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> simp [Op.Fixed]

/-- A run of `segwitLock` that does not fail ends with `5h + c` items fewer than its witness
    has, for `c ≤ h` pins and `h + c ≤ n` (so that the drops remove `n - h - c` items).

    Proof: `step_length` and `run_length` give the change of the stack length of a run as the
    sum of the `Op.delta` of its opcodes (`segwitLock` has no `OP_CHECKMULTISIG(VERIFY)`), and
    `segwitLock_delta` sums it over the lock. -/
theorem segwit_length {n c : ℕ} (env : Env) (p : Fin n → Bytes) (pub : Bytes) (lims : List ℕ)
    (hc : c ≤ lims.length) (hn : lims.length + c ≤ n) (w : Stack) {s : Stack}
    (hrun : run env 0 (segwitLock p pub lims c) w = some s) :
    s.length + 5 * lims.length + c = w.length := by
  have h := run_length (segwitLock_fixed p pub lims) hrun
  rw [segwitLock_delta p pub lims hc hn] at h
  omega

end Introspection.PQSB.Script
