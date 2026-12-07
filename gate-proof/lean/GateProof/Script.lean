/-
The script of a gate, as a small stack machine.

The algebra takes as given what the script checks: the opening hashes to the stored value, `T` is
within the byte limit, and the four signature checks hold for the digests before and after the
separator. This file models the opcodes the gate uses and proves that the script of
`multisig/research/scripts/crossed_gate.py` accepts exactly then.

What the model takes as parameters, and so does not prove: how bytes parse into a signature or a
key, the hash, and the digest as a function of where the script code starts and of the signature
type. The digest of BIP 143 is not computed.
-/
import GateProof.Chance

namespace Gate

open Finset
open scoped Classical

/-- A stack item: a byte string. -/
abbrev Bytes := List UInt8

/-- What the machine takes from outside. `Ty` is the type of signature types. -/
structure Env (n : ℕ) (Ty : Type) where
  /-- the first number of a point -/
  fn : ZMod n → ZMod n
  /-- a signature with its type byte, if the bytes are one -/
  parseSig : Bytes → Option (ZMod n × ZMod n × Ty)
  /-- the scalar of a key, if the bytes are one -/
  parseKey : Bytes → Option (ZMod n)
  /-- the digest of the transaction, for script code that starts at a position, and a type -/
  digest : ℕ → Ty → ZMod n
  /-- `OP_HASH160` -/
  hash160 : Bytes → Bytes
  /-- a number as a stack item -/
  ofNum : ℕ → Bytes
  /-- a stack item as a number -/
  numOf : Bytes → Option ℕ
  /-- whether a stack item counts as true -/
  truthy : Bytes → Bool
  /-- numbers below 2^31, which Bitcoin reads from at most four bytes, come back as they were -/
  numOf_ofNum : ∀ k, k < 2 ^ 31 → numOf (ofNum k) = some k
  truthy_one : truthy (ofNum 1) = true
  truthy_zero : truthy (ofNum 0) = false

/-- The opcodes a gate uses. A separator carries the position at which the script code starts once
it has run. -/
inductive Op
  | push (b : Bytes)
  | num (k : ℕ)
  | dup | drop | twoDrop | over | nop
  | pick | roll | min
  | size | lessThanOrEqual | verify
  | hash160 | equalVerify
  | checkSigVerify | checkSig
  | codeSeparator (pos : ℕ)

/-- An instruction: an opcode, or `OP_IF ... OP_ELSE ... OP_ENDIF` around two runs of opcodes. -/
inductive Instr
  | op (o : Op)
  | ifElse (thn els : List Op)

/-- The state: the stack, top first, and where the script code starts for the next signature
check. -/
structure State where
  stack : List Bytes
  sep : ℕ

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-- `OP_CHECKSIG` succeeds: the two items parse, and the signature verifies under the key for the
digest of the script code from the last separator and of the signature's type. -/
def CheckSig (E : Env n Ty) (sep : ℕ) (sig key : Bytes) : Prop :=
  ∃ r s τ Q, E.parseSig sig = some (r, s, τ) ∧ E.parseKey key = some Q ∧
    Verify E.fn Q (E.digest sep τ) r s

/-- One opcode. `none` is a failed script. -/
noncomputable def stepOp (E : Env n Ty) : Op → State → Option State
  | .push b, st => some { st with stack := b :: st.stack }
  | .num k, st => some { st with stack := E.ofNum k :: st.stack }
  | .dup, ⟨a :: s, sep⟩ => some ⟨a :: a :: s, sep⟩
  | .drop, ⟨_ :: s, sep⟩ => some ⟨s, sep⟩
  | .twoDrop, ⟨_ :: _ :: s, sep⟩ => some ⟨s, sep⟩
  | .over, ⟨a :: b :: s, sep⟩ => some ⟨b :: a :: b :: s, sep⟩
  | .nop, st => some st
  | .pick, ⟨t :: s, sep⟩ => (E.numOf t).bind fun k => (s[k]?).map fun x => ⟨x :: s, sep⟩
  | .roll, ⟨t :: s, sep⟩ => (E.numOf t).bind fun k => (s[k]?).map fun x => ⟨x :: s.eraseIdx k, sep⟩
  | .min, ⟨b :: a :: s, sep⟩ =>
      (E.numOf a).bind fun ka => (E.numOf b).map fun kb => ⟨E.ofNum (Nat.min ka kb) :: s, sep⟩
  | .size, ⟨a :: s, sep⟩ =>
      if a.length < 2 ^ 31 then some ⟨E.ofNum a.length :: a :: s, sep⟩ else none
  | .lessThanOrEqual, ⟨b :: a :: s, sep⟩ =>
      (E.numOf a).bind fun ka => (E.numOf b).map fun kb =>
        ⟨E.ofNum (if ka ≤ kb then 1 else 0) :: s, sep⟩
  | .verify, ⟨t :: s, sep⟩ => if E.truthy t then some ⟨s, sep⟩ else none
  | .hash160, ⟨a :: s, sep⟩ => some ⟨E.hash160 a :: s, sep⟩
  | .equalVerify, ⟨b :: a :: s, sep⟩ => if a = b then some ⟨s, sep⟩ else none
  | .checkSigVerify, ⟨key :: sig :: s, sep⟩ =>
      if CheckSig E sep sig key then some ⟨s, sep⟩ else none
  | .checkSig, ⟨key :: sig :: s, sep⟩ =>
      some ⟨E.ofNum (if CheckSig E sep sig key then 1 else 0) :: s, sep⟩
  | .codeSeparator pos, st => some { st with sep := pos }
  | _, _ => none

/-- A run of opcodes. -/
noncomputable def run (E : Env n Ty) : List Op → State → Option State
  | [], st => some st
  | o :: os, st => (stepOp E o st).bind (run E os)

/-- One instruction. -/
noncomputable def stepInstr (E : Env n Ty) : Instr → State → Option State
  | .op o, st => stepOp E o st
  | .ifElse thn els, ⟨t :: s, sep⟩ => run E (if E.truthy t then thn else els) ⟨s, sep⟩
  | .ifElse _ _, ⟨[], _⟩ => none

/-- A script. -/
noncomputable def runScript (E : Env n Ty) : List Instr → State → Option State
  | [], st => some st
  | i :: is, st => (stepInstr E i st).bind (runScript E is)

/-- A witness script accepts when it ends with exactly one item, and that item is true. -/
def Accepts (E : Env n Ty) (script : List Instr) (witness : List Bytes) : Prop :=
  ∃ x sep, runScript E script ⟨witness, 0⟩ = some ⟨[x], sep⟩ ∧ E.truthy x = true

theorem run_append (E : Env n Ty) (a b : List Op) (st : State) :
    run E (a ++ b) st = (run E a st).bind (run E b) := by
  induction a generalizing st with
  | nil => rfl
  | cons o os ih =>
    simp only [List.cons_append, run]
    cases stepOp E o st with
    | none => rfl
    | some st' => simpa using ih st'

/-! ### The fragments of a gate -/

/-- `OP_DUP OP_HASH160 <h> OP_EQUALVERIFY`: the item on top hashes to `h`. -/
def hashCheck (h : Bytes) : List Op := [.dup, .hash160, .push h, .equalVerify]

/-- `3 OP_PICK OP_SIZE <cap> OP_LESSTHANOREQUAL OP_VERIFY OP_DROP`: the item three below the top
has at most `cap` bytes. -/
def sizeCheck (cap : ℕ) : List Op := [.num 3, .pick, .size, .num cap, .lessThanOrEqual, .verify, .drop]

/-- The crossed checks before the separator: `H` under `A`, then `T` under `B`. -/
def checksX : List Op :=
  [.dup, .num 3, .pick, .checkSigVerify, .num 3, .pick, .num 2, .pick, .checkSigVerify]

/-- The crossed checks after the separator: `H` under `B`, then `T` under `A`. -/
def checksY : List Op :=
  [.dup, .num 2, .pick, .checkSigVerify, .num 3, .pick, .num 3, .pick, .checkSigVerify]

theorem run_hashCheck (E : Env n Ty) (h H : Bytes) (s : List Bytes) (sep : ℕ) :
    run E (hashCheck h) ⟨H :: s, sep⟩ = if E.hash160 H = h then some ⟨H :: s, sep⟩ else none := by
  simp [hashCheck, run, stepOp]

theorem run_sizeCheck (E : Env n Ty) (cap : ℕ) (hcap : cap < 2 ^ 31) (H B A T : Bytes)
    (s : List Bytes) (sep : ℕ) :
    run E (sizeCheck cap) ⟨H :: B :: A :: T :: s, sep⟩ =
      if T.length ≤ cap then some ⟨H :: B :: A :: T :: s, sep⟩ else none := by
  have h3 := E.numOf_ofNum 3 (by norm_num)
  have hc := E.numOf_ofNum cap hcap
  by_cases hT : T.length < 2147483648
  · have hl := E.numOf_ofNum T.length hT
    by_cases hle : T.length ≤ cap <;>
      simp [sizeCheck, run, stepOp, h3, hc, hl, hT, hle, E.truthy_one, E.truthy_zero]
  · have hle : ¬T.length ≤ cap := by omega
    simp [sizeCheck, run, stepOp, h3, hT, hle]

theorem run_checksX (E : Env n Ty) (H B A T : Bytes) (s : List Bytes) (sep : ℕ) :
    run E checksX ⟨H :: B :: A :: T :: s, sep⟩ =
      if CheckSig E sep H A ∧ CheckSig E sep T B then some ⟨H :: B :: A :: T :: s, sep⟩
      else none := by
  by_cases h1 : CheckSig E sep H A <;> by_cases h2 : CheckSig E sep T B <;>
    simp [checksX, run, stepOp, E.numOf_ofNum 3 (by norm_num), E.numOf_ofNum 2 (by norm_num), h1, h2]

theorem run_checksY (E : Env n Ty) (H B A T : Bytes) (s : List Bytes) (sep : ℕ) :
    run E checksY ⟨H :: B :: A :: T :: s, sep⟩ =
      if CheckSig E sep H B ∧ CheckSig E sep T A then some ⟨H :: B :: A :: T :: s, sep⟩
      else none := by
  by_cases h1 : CheckSig E sep H B <;> by_cases h2 : CheckSig E sep T A <;>
    simp [checksY, run, stepOp, E.numOf_ofNum 3 (by norm_num), E.numOf_ofNum 2 (by norm_num), h1, h2]

/-! ### The gate of `crossed_gate.py` -/

/-- The opcodes of a gate after its slot. -/
def gateOps (h : Bytes) (cap posMid : ℕ) : List Op :=
  hashCheck h ++ (sizeCheck cap ++ (checksX ++ (Op.codeSeparator posMid :: (checksY ++
    [Op.twoDrop, Op.twoDrop, Op.num 1]))))

/-- The script of one gate with one opening, as `crossed_gate.py` builds it:

    OP_IF OP_CODESEPARATOR OP_ELSE OP_CODESEPARATOR OP_ENDIF
    OP_DUP OP_HASH160 <h> OP_EQUALVERIFY
    3 OP_PICK OP_SIZE <cap> OP_LESSTHANOREQUAL OP_VERIFY OP_DROP
    OP_DUP 3 OP_PICK OP_CHECKSIGVERIFY   3 OP_PICK 2 OP_PICK OP_CHECKSIGVERIFY   OP_CODESEPARATOR
    OP_DUP 2 OP_PICK OP_CHECKSIGVERIFY   3 OP_PICK 3 OP_PICK OP_CHECKSIGVERIFY
    OP_2DROP OP_2DROP OP_1

`posA`, `posB` and `posMid` are where the script code starts after each of the three separators. -/
def gateScript (h : Bytes) (cap posA posB posMid : ℕ) : List Instr :=
  Instr.ifElse [Op.codeSeparator posA] [Op.codeSeparator posB] :: (gateOps h cap posMid).map Instr.op

theorem runScript_ops (E : Env n Ty) (ops : List Op) (st : State) :
    runScript E (ops.map Instr.op) st = run E ops st := by
  induction ops generalizing st with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, runScript, stepInstr, run]
    cases stepOp E o st with
    | none => rfl
    | some st' => simpa using ih st'

/-- The opcodes after the slot, run on `T`, `A`, `B`, `H`: they leave one true item exactly when
the hash, the length and the four checks hold. -/
theorem run_gateOps (E : Env n Ty) (h : Bytes) (cap posMid pos : ℕ) (hcap : cap < 2 ^ 31)
    (T A B H : Bytes) :
    run E (gateOps h cap posMid) ⟨[H, B, A, T], pos⟩ =
      if E.hash160 H = h ∧ T.length ≤ cap ∧ (CheckSig E pos H A ∧ CheckSig E pos T B) ∧
          (CheckSig E posMid H B ∧ CheckSig E posMid T A)
      then some ⟨[E.ofNum 1], posMid⟩ else none := by
  unfold gateOps
  rw [run_append, run_hashCheck]
  by_cases c1 : E.hash160 H = h
  swap
  · simp [c1]
  rw [if_pos c1, Option.bind_some, run_append, run_sizeCheck E cap hcap]
  by_cases c2 : T.length ≤ cap
  swap
  · simp [c2]
  rw [if_pos c2, Option.bind_some, run_append, run_checksX]
  by_cases c3 : CheckSig E pos H A ∧ CheckSig E pos T B
  swap
  · rw [if_neg c3, if_neg (fun hh => c3 hh.2.2.1)]; rfl
  rw [if_pos c3, Option.bind_some]
  have hsep : run E (Op.codeSeparator posMid :: (checksY ++ [Op.twoDrop, Op.twoDrop, Op.num 1]))
      ⟨[H, B, A, T], pos⟩ =
      (run E checksY ⟨[H, B, A, T], posMid⟩).bind (run E [Op.twoDrop, Op.twoDrop, Op.num 1]) := by
    rw [run, stepOp, Option.bind_some, run_append]
  rw [hsep, run_checksY]
  by_cases c4 : CheckSig E posMid H B ∧ CheckSig E posMid T A
  swap
  · rw [if_neg c4, if_neg (fun hh => c4 hh.2.2.2)]; rfl
  rw [if_pos c4, if_pos ⟨c1, c2, c3, c4⟩]
  rfl

/-- **The script accepts exactly what the algebra assumes.** With the witness `T`, `A`, `B`, `H`
and the slot item on top, the gate accepts exactly when `H` hashes to the stored value, `T` has at
most `cap` bytes, and the four signature checks succeed: `H` under `A` and `T` under `B` for the
script code after the slot's separator, `H` under `B` and `T` under `A` for the script code after
the middle one. -/
theorem gateScript_accepts_iff (E : Env n Ty) (h : Bytes) (cap posA posB posMid : ℕ)
    (T A B H slot : Bytes) (hcap : cap < 2 ^ 31) :
    Accepts E (gateScript h cap posA posB posMid) [slot, H, B, A, T] ↔
      E.hash160 H = h ∧ T.length ≤ cap ∧
      (CheckSig E (if E.truthy slot then posA else posB) H A ∧
        CheckSig E (if E.truthy slot then posA else posB) T B) ∧
      (CheckSig E posMid H B ∧ CheckSig E posMid T A) := by
  have hslot : stepInstr E (Instr.ifElse [Op.codeSeparator posA] [Op.codeSeparator posB])
      ⟨[slot, H, B, A, T], 0⟩ = some ⟨[H, B, A, T], if E.truthy slot then posA else posB⟩ := by
    by_cases ht : E.truthy slot <;> simp [stepInstr, run, stepOp, ht]
  unfold Accepts gateScript
  rw [runScript, hslot, Option.bind_some, runScript_ops, run_gateOps E h cap posMid _ hcap]
  constructor
  · rintro ⟨x, sep, hrun, -⟩
    by_contra hc
    rw [if_neg hc] at hrun
    exact absurd hrun (by simp)
  · intro hc
    exact ⟨E.ofNum 1, posMid, by rw [if_pos hc], E.truthy_one⟩

/-! ### From the script to the count -/

/-- **If the script accepts, the algebra's hypothesis holds.** Two assumptions on the parameters
stand in for A2 and A3: only the committed opening `H0` has its hash, and the bytes of a signature
are as long as its strict encoding. Then an accepting witness gives a signature within the limit
and keys for which the four checks of `Checks` hold, with the digests of the script code after the
chosen slot separator and after the middle one. -/
theorem gateScript_sound (E : Env n Ty) {H0 : Bytes} {r0 s0 : ZMod n} {τ0 : Ty}
    (hH0 : E.parseSig H0 = some (r0, s0, τ0))
    (hhash : ∀ H, E.hash160 H = E.hash160 H0 → H = H0)
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    {cap posA posB posMid : ℕ} (hcap31 : cap < 2 ^ 31) {T A B H slot : Bytes}
    (hacc : Accepts E (gateScript (E.hash160 H0) cap posA posB posMid) [slot, H, B, A, T]) :
    ∃ τ a b r s, (r, s) ∈ shortSigs (n := n) cap ∧
      Checks E.fn r0 s0 (E.digest (if E.truthy slot then posA else posB) τ0) (E.digest posMid τ0)
        (E.digest (if E.truthy slot then posA else posB) τ) (E.digest posMid τ) a b r s := by
  obtain ⟨hh, hcap, ⟨hHA, hTB⟩, hHB, hTA⟩ := (gateScript_accepts_iff E _ cap posA posB posMid
    T A B H slot hcap31).mp hacc
  obtain rfl := hhash H hh
  obtain ⟨r1, s1, τ1, a, p1, ka, v1⟩ := hHA
  obtain ⟨r, s, τ, b, pT, kb, v2⟩ := hTB
  obtain ⟨r3, s3, τ3, b', p3, kb', v3⟩ := hHB
  obtain ⟨r4, s4, τ4, a', p4, ka', v4⟩ := hTA
  rw [hH0] at p1 p3
  rw [pT] at p4
  rw [kb] at kb'
  rw [ka] at ka'
  simp only [Option.some.injEq, Prod.mk.injEq] at p1 p3 p4 kb' ka'
  obtain ⟨rfl, rfl, rfl⟩ := p1
  obtain ⟨rfl, rfl, rfl⟩ := p3
  obtain ⟨rfl, rfl, rfl⟩ := p4
  subst kb' ka'
  refine ⟨τ, a, b, r, s, ?_, v1, v2, v3, v4⟩
  simp only [shortSigs, mem_filter, mem_univ, true_and]
  exact ⟨v2.1, v2.2.1, by rw [← hlen T r s τ pT v2.1 v2.2.1]; exact hcap⟩

/-- The same as an event on the digests of the transaction: if the script accepts some witness of
five items, the transaction is in `txPass2`, whose chance `gate_chance_two_digests` bounds. -/
theorem gateScript_txPass2 [Fintype Ty] (E : Env n Ty) {H0 : Bytes} {r0 s0 : ZMod n} {τ0 : Ty}
    (hH0 : E.parseSig H0 = some (r0, s0, τ0))
    (hhash : ∀ H, E.hash160 H = E.hash160 H0 → H = H0)
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    {cap posA posB posMid : ℕ} (hcap31 : cap < 2 ^ 31) {T A B H slot : Bytes}
    (hacc : Accepts E (gateScript (E.hash160 H0) cap posA posB posMid) [slot, H, B, A, T]) :
    (fun τ => (E.digest posA τ, E.digest posB τ, E.digest posMid τ) : Digests2 n Ty) ∈
      txPass2 E.fn r0 s0 (shortSigs cap) τ0 := by
  obtain ⟨τ, a, b, r, s, hmem, hc⟩ := gateScript_sound E hH0 hhash hlen hcap31 hacc
  simp only [txPass2, viaA, viaB, txPass, mem_union, mem_filter, mem_univ, true_and]
  by_cases ht : E.truthy slot
  · left
    simp only [ht, if_true] at hc
    exact ⟨τ, a, b, r, s, hmem, hc⟩
  · right
    simp only [ht] at hc
    exact ⟨τ, a, b, r, s, hmem, hc⟩

end Gate
