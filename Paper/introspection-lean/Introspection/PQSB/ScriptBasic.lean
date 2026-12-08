import Introspection.PQSB.Layout

/-! A model of Bitcoin Script for the two PQSB locks: the opcodes they use, with Bitcoin
    Core's consensus rules where they matter (`src/script/interpreter.cpp`, `EvalScript`).

    * Stack items are `Bytes`, strings of at most 520 bytes (`MAX_SCRIPT_ELEMENT_SIZE`): a
      push or witness item over 520 bytes fails in Core (`EvalScript`, `ExecuteWitnessScript`),
      and no modelled opcode makes a longer item. The stack is a list, top first.
    * Numbers are `CScriptNum` (`script.h`): little-endian, sign in the top bit of the last
      byte. An operand has at most 4 bytes (`nMaxNumSize`), else the script fails. A
      non-minimal encoding is accepted: `SCRIPT_VERIFY_MINIMALDATA` is policy only, for bare
      scripts and witness v0 alike. Results are written in the shortest form (`serialize`).
    * `OP_PICK`, `OP_ROLL` fail on a negative index or one past the stack.
    * Hashes go through the tagged oracle `H` of `Layout.lean`: `OP_SHA1` is `read .sha1` of the
      point `(sha1, x)`, `OP_HASH160` is RIPEMD160 of SHA256, two points.
    * `OP_CHECKSIG` pushes `sigOk pc sig pub` for a function `sigOk` that the theorems quantify
      over: in Core the result is a function of the signature, the key and the script code
      after the last executed `OP_CODESEPARATOR` (for a bare script also `FindAndDelete` of
      the signature), and in a script with no branch that script code is fixed by the
      position `pc` of the opcode. A signature that is not strict DER makes Core fail
      (`SCRIPT_VERIFY_DERSIG`) where the model only pushes a result: the model accepts more.
      `OP_CHECKMULTISIG` takes its counts and items as Core does, needs an empty dummy
      (`SCRIPT_VERIFY_NULLDUMMY`, consensus since segwit) and pushes `msOk pc sigs keys`.
    * Not modelled, each only makes Core fail more often: the 1,000-item stack limit, the
      201-operation limit, the 10,000-byte script limit, the DER rule, `OP_CODESEPARATOR`'s
      policy rules (`SCRIPT_VERIFY_CONST_SCRIPTCODE`).

    A run fails for good on the first failing opcode (`run`). A bare scriptPubKey accepts when
    the stack ends non-empty with a true top (`VerifyScript`; `SCRIPT_VERIFY_CLEANSTACK` is
    policy there); a P2WSH witness script when exactly one true item is left
    (`ExecuteWitnessScript`, consensus for witness v0). -/
namespace Introspection.PQSB.Script

/-! ## Script numbers -/

/-- The byte `n mod 256`. -/
def byte (n : ℕ) : Byte := ⟨n % 256, Nat.mod_lt _ (by decide)⟩

/-- Little-endian bytes of `m` with no trailing zero byte. -/
def leBytes (m : ℕ) : List Byte :=
  if m = 0 then [] else byte m :: leBytes (m / 256)
termination_by m
decreasing_by omega

/-- The value of little-endian bytes. -/
def leVal : List Byte → ℕ
  | [] => 0
  | b :: l => b.val + 256 * leVal l

/-- `CScriptNum::serialize`: the shortest encoding, the sign in the top bit of the last byte. -/
def encodeRaw (z : ℤ) : List Byte :=
  match (leBytes z.natAbs).getLast? with
  | none => []
  | some top =>
    if 128 ≤ top.val then leBytes z.natAbs ++ [if z < 0 then 128 else 0]
    else if z < 0 then (leBytes z.natAbs).dropLast ++ [byte (top.val + 128)]
    else leBytes z.natAbs

/-- `CScriptNum::set_vch`: the value of an encoding, minimal or not. -/
def decodeRaw (l : List Byte) : ℤ :=
  match l.getLast? with
  | none => 0
  | some top =>
    if 128 ≤ top.val then -((leVal (l.dropLast ++ [byte (top.val - 128)]) : ℕ) : ℤ)
    else (leVal l : ℤ)

/-- The empty item: `OP_0`, false, and the number 0. -/
def empty : Bytes := ⟨[], by simp⟩

/-- The stack item of a number. -/
def encode (z : ℤ) : Bytes := Bytes.ofList (encodeRaw z)

/-- A number operand: at most 4 bytes (`CScriptNum`'s `nMaxNumSize`), else the script fails. -/
def decode (b : Bytes) : Option ℤ := if b.val.length ≤ 4 then some (decodeRaw b.val) else none

theorem leVal_leBytes (m : ℕ) : leVal (leBytes m) = m := by
  rw [leBytes]
  split_ifs with h
  · simp [leVal, h]
  · simp only [leVal, byte]
    rw [leVal_leBytes (m / 256)]
    omega
termination_by m
decreasing_by omega

theorem leVal_append_zero (l : List Byte) : leVal (l ++ [0]) = leVal l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [leVal, ih]

theorem leBytes_zero : leBytes 0 = [] := by
  rw [leBytes]
  simp

theorem byte_val (n : ℕ) : (byte n).val = n % 256 := rfl

theorem decodeRaw_concat (l : List Byte) (b : Byte) :
    decodeRaw (l ++ [b]) =
      if 128 ≤ b.val then -((leVal (l ++ [byte (b.val - 128)]) : ℕ) : ℤ)
      else (leVal (l ++ [b]) : ℤ) := by
  simp [decodeRaw]

theorem decodeRaw_encodeRaw (z : ℤ) : decodeRaw (encodeRaw z) = z := by
  have hv := leVal_leBytes z.natAbs
  unfold encodeRaw
  rcases hl : (leBytes z.natAbs).getLast? with _ | top
  · rw [List.getLast?_eq_none_iff] at hl
    rw [hl] at hv
    simp only [leVal] at hv
    simp [decodeRaw, Int.natAbs_eq_zero.mp hv.symm]
  · obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp hl
    rw [hl'] at hv ⊢
    have htop := top.isLt
    by_cases h1 : 128 ≤ top.val <;> by_cases hz : z < 0
    · have h0 : byte ((128 : Byte).val - 128) = 0 := rfl
      have h128 : 128 ≤ (128 : Byte).val := le_refl 128
      simp only [h1, hz, ite_true]
      rw [decodeRaw_concat]
      simp only [h128, ↓reduceIte, h0, leVal_append_zero, hv]
      omega
    · have h0 : ¬ 128 ≤ (0 : Byte).val := by decide
      simp only [h1, hz, ite_true, ite_false]
      rw [decodeRaw_concat]
      simp only [h0, ↓reduceIte, leVal_append_zero, hv]
      omega
    · have hb : (byte (top.val + 128)).val = top.val + 128 := by rw [byte_val]; omega
      have hb' : byte (top.val + 128 - 128) = top := by
        ext
        rw [byte_val]
        omega
      simp only [h1, hz, ite_true, ite_false, List.dropLast_concat]
      rw [decodeRaw_concat, hb]
      simp only [show 128 ≤ top.val + 128 by omega, ↓reduceIte, hb', hv]
      omega
    · simp only [h1, hz, ite_false]
      rw [decodeRaw_concat]
      simp only [h1, ↓reduceIte, hv]
      omega

theorem length_leBytes_le {m j : ℕ} (h : m < 256 ^ j) : (leBytes m).length ≤ j := by
  induction j generalizing m with
  | zero =>
    have : m = 0 := by simpa using h
    subst this
    simp [leBytes_zero]
  | succ j ih =>
    rw [leBytes]
    split_ifs
    · simp
    · simp only [List.length_cons, Nat.add_le_add_iff_right]
      exact ih (by rw [pow_succ] at h; omega)

theorem length_encodeRaw_le (z : ℤ) : (encodeRaw z).length ≤ (leBytes z.natAbs).length + 1 := by
  unfold encodeRaw
  rcases (leBytes z.natAbs).getLast? with _ | top
  · simp
  · dsimp only
    split_ifs <;> simp

/-- A decoded number is the number encoded: the 520-byte cut never meets a 4-byte operand. -/
theorem decode_encode {z v : ℤ} (h : decode (encode z) = some v) : v = z := by
  unfold decode encode Bytes.ofList at h
  split_ifs at h with hl
  have hl' : (encodeRaw z).length ≤ 520 := by
    simp only [List.length_take] at hl
    omega
  simp only [List.take_of_length_le hl', Option.some.injEq] at h
  rw [← h, decodeRaw_encodeRaw]

/-- A natural number below `256^3` decodes back. -/
theorem decode_encode_nat {m : ℕ} (hm : m < 256 ^ 3) : decode (encode m) = some (m : ℤ) := by
  have h3 := length_leBytes_le hm
  have h4 := length_encodeRaw_le (m : ℤ)
  simp only [Int.natAbs_natCast] at h4
  have hl : (encodeRaw m).length ≤ 4 := by omega
  simp only [decode, encode, Bytes.ofList, List.take_of_length_le (show (encodeRaw m).length ≤ 520
    by omega), hl, ↓reduceIte, decodeRaw_encodeRaw]

theorem encode_zero : encode 0 = empty := by
  simp [encode, encodeRaw, leBytes_zero, Bytes.ofList, empty]

/-- An item of more than 4 bytes is no number. -/
theorem decode_of_four_lt {b : Bytes} (h : 4 < b.val.length) : decode b = none := by
  simp [decode, show ¬ b.val.length ≤ 4 by omega]

/-! ## Opcodes -/

/-- The opcodes of the PQSB locks. `push b` is a push of `b` in its shortest form (`OP_0`,
    a direct push, `OP_PUSHDATA1` or `OP_PUSHDATA2`); `small i` is `OP_(i+1)`. `threeDup`,
    `sub` and `abs` (`OP_3DUP`, `OP_SUB`, `OP_ABS`) serve the lock with tags
    (`TagsBasic.lean`); in Core v32.1 (`src/script/interpreter.cpp`): `OP_3DUP` (lines 727-739)
    needs three items and pushes copies of them in their order, `OP_ABS` (lines 929-953) and
    `OP_SUB` (lines 955-1000) read their operands as `CScriptNum` of at most 4 bytes, the
    second operand of `OP_SUB` on top (`bn1 - bn2`, `bn2 = stacktop(-1)`), and push the
    result's shortest encoding, which may have 5 bytes and then fails as a later operand. -/
inductive Op
  | push (b : Bytes)
  | small (i : Fin 16)
  | depth | drop | twoDrop | dup | twoDup | over | pick | roll
  | min | add | size | equal | equalVerify | verify
  | sha1 | sha256 | ripemd160 | hash160
  | codeSep | checkSig | checkSigVerify | checkMultiSig | checkMultiSigVerify
  | threeDup | sub | abs

/-- The shortest push of the number `v ≥ 0` (`script.num`): `OP_0`, `OP_1` to `OP_16`, or a
    push of its encoding. -/
def numOp (v : ℕ) : Op :=
  if v = 0 then .push empty
  else if h : v ≤ 16 then .small ⟨v - 1, by omega⟩
  else .push (encode v)

/-- The script's view of an execution: the oracle and the signature checks. -/
structure Env where
  H : Point → Answer
  sigOk : ℕ → Bytes → Bytes → Bool
  msOk : ℕ → List Bytes → List Bytes → Bool

/-- A stack, top first. -/
abbrev Stack := List Bytes

def sha1 (H : Point → Answer) (x : Bytes) : Bytes := read .sha1 (H (.sha1, x))
def sha256 (H : Point → Answer) (x : Bytes) : Bytes := read .sha256 (H (.sha256, x))
def ripemd160 (H : Point → Answer) (x : Bytes) : Bytes := read .ripemd160 (H (.ripemd160, x))
def hash160 (H : Point → Answer) (x : Bytes) : Bytes := ripemd160 H (sha256 H x)

/-- `vchTrue` and `vchFalse`. -/
def boolItem : Bool → Bytes
  | true => ⟨[1], by simp⟩
  | false => empty

/-- `CastToBool`: some byte is not zero, other than a sign bit alone in the last byte. -/
def castToBool (b : Bytes) : Bool :=
  match b.val.reverse with
  | [] => false
  | top :: rest => (top.val != 0 && top.val != 128) || rest.any (· != 0)

/-- `OP_CHECKMULTISIG(VERIFY)` before its result: the key count (0 to 20) and the keys, the
    signature count (0 to the key count) and the signatures, then the dummy, which must be
    empty. The result and the stack under the dummy. -/
def multisig (env : Env) (pc : ℕ) : Stack → Option (Bool × Stack)
  | x :: s => do
    let nk ← decode x
    if nk < 0 ∨ 20 < nk then none else
    match s.drop nk.toNat with
    | y :: r => do
      let ns ← decode y
      if ns < 0 ∨ nk < ns then none else
      match r.drop ns.toNat with
      | d :: rest =>
        if d.val = [] then some (env.msOk pc (r.take ns.toNat) (s.take nk.toNat), rest) else none
      | [] => none
    | [] => none
  | [] => none

/-- One opcode at position `pc`; `none` is a failure. -/
def step (env : Env) (pc : ℕ) : Op → Stack → Option Stack
  | .push b, s => some (b :: s)
  | .small i, s => some (encode (i.val + 1) :: s)
  | .depth, s => some (encode s.length :: s)
  | .drop, _ :: s => some s
  | .twoDrop, _ :: _ :: s => some s
  | .dup, x :: s => some (x :: x :: s)
  | .twoDup, x :: y :: s => some (x :: y :: x :: y :: s)
  | .over, x :: y :: s => some (y :: x :: y :: s)
  | .pick, x :: s => do
    let n ← decode x
    if n < 0 then none else (· :: s) <$> s[n.toNat]?
  | .roll, x :: s => do
    let n ← decode x
    if n < 0 then none else (· :: s.eraseIdx n.toNat) <$> s[n.toNat]?
  | .min, b :: a :: s => do
    let a' ← decode a
    let b' ← decode b
    some (encode (min a' b') :: s)
  | .add, b :: a :: s => do
    let a' ← decode a
    let b' ← decode b
    some (encode (a' + b') :: s)
  | .sub, b :: a :: s => do
    let a' ← decode a
    let b' ← decode b
    some (encode (a' - b') :: s)
  | .abs, x :: s => do
    let x' ← decode x
    some (encode |x'| :: s)
  | .threeDup, x :: y :: z :: s => some (x :: y :: z :: x :: y :: z :: s)
  | .size, x :: s => some (encode x.val.length :: x :: s)
  | .equal, b :: a :: s => some (boolItem (decide (a = b)) :: s)
  | .equalVerify, b :: a :: s => if a = b then some s else none
  | .verify, x :: s => if castToBool x then some s else none
  | .sha1, x :: s => some (sha1 env.H x :: s)
  | .sha256, x :: s => some (sha256 env.H x :: s)
  | .ripemd160, x :: s => some (ripemd160 env.H x :: s)
  | .hash160, x :: s => some (hash160 env.H x :: s)
  | .codeSep, s => some s
  | .checkSig, pub :: sig :: s => some (boolItem (env.sigOk pc sig pub) :: s)
  | .checkSigVerify, pub :: sig :: s => if env.sigOk pc sig pub then some s else none
  | .checkMultiSig, s => (multisig env pc s).map fun r => boolItem r.1 :: r.2
  | .checkMultiSigVerify, s => (multisig env pc s).bind fun r => if r.1 then some r.2 else none
  | _, _ => none

/-- Run the opcodes from position `pc`; the first failure is final. -/
def run (env : Env) : ℕ → List Op → Stack → Option Stack
  | _, [], s => some s
  | pc, o :: ops, s => (step env pc o s).bind (run env (pc + 1) ops)

/-- A bare scriptPubKey accepts the stack `w` that its scriptSig left. -/
def AcceptsBare (env : Env) (script : List Op) (w : Stack) : Prop :=
  ∃ x s, run env 0 script w = some (x :: s) ∧ castToBool x = true

/-- A P2WSH witness script accepts the witness items `w`. -/
def AcceptsWitness (env : Env) (script : List Op) (w : Stack) : Prop :=
  ∃ x, run env 0 script w = some [x] ∧ castToBool x = true

/-! ## Facts about runs -/

theorem run_append (env : Env) (pc : ℕ) (a b : List Op) (s : Stack) :
    run env pc (a ++ b) s = (run env pc a s).bind (run env (pc + a.length) b) := by
  induction a generalizing pc s with
  | nil => simp [run]
  | cons o a ih =>
    simp only [List.cons_append, run, ih, Option.bind_assoc, List.length_cons]
    congr 1
    funext s'
    rw [Nat.add_assoc, Nat.add_comm 1]

theorem run_cons (env : Env) (pc : ℕ) (o : Op) (ops : List Op) (s : Stack) :
    run env pc (o :: ops) s = (step env pc o s).bind (run env (pc + 1) ops) := rfl

/-- The pushes of a list, last item first: the list ends on top in its order. -/
def pushes (l : List Bytes) : List Op := l.reverse.map .push

theorem run_pushes (env : Env) (pc : ℕ) (l : List Bytes) (s : Stack) :
    run env pc (pushes l) s = some (l ++ s) := by
  induction l generalizing pc s with
  | nil => rfl
  | cons x l ih =>
    simp only [pushes, List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [run_append, ih]
    rfl

theorem step_numOp (env : Env) (pc v : ℕ) (s : Stack) :
    step env pc (numOp v) s = some (encode v :: s) := by
  unfold numOp
  split_ifs with h0 h16
  · subst h0
    simp [step, encode_zero]
  · simp only [step]
    congr
    omega
  · rfl

theorem step_pick_numOp {env : Env} {pc d : ℕ} (hd : d < 256 ^ 3) (s : Stack) :
    step env pc .pick (encode d :: s) = (· :: s) <$> s[d]? := by
  simp [step, decode_encode_nat hd]

theorem step_roll_numOp {env : Env} {pc d : ℕ} (hd : d < 256 ^ 3) (s : Stack) :
    step env pc .roll (encode d :: s) = (· :: s.eraseIdx d) <$> s[d]? := by
  simp [step, decode_encode_nat hd]

end Introspection.PQSB.Script
