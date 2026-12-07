/-
The gate lock as `gate_lock.py` emits it, as bytes, and what it means for the script to accept an
arbitrary witness.

The lock is `GateLock(first=False, spaced=True, slots=False, tight=True)` with any number of
banks, a byte limit for each gate and the optional padding of `fit=True`. This file

* writes the script out as bytes, opcode for opcode (`lockBytes`). `EmitCheck.lean` prints those
  bytes for a given lock, and `gate-proof/check/banked_model_check.py` compares them with the
  script that `GateLock` built;
* gives the script its meaning on any stack (`runGates`), with the choice of a bank by nested
  `OP_IF`, and with the place where the script code starts after each `OP_CODESEPARATOR` computed
  from the bytes emitted in front of it;
* proves that if the lock accepts a witness stack, whatever is on it, then the stack is laid out
  as the items of the gates, and every gate's opening hashes to an entry of that gate's table,
  its `T` is within the gate's limit, and the four checks hold for the digests of the script code
  that follows each of the gate's two separators (`lock_sound`).

The digest is a function of the script code as bytes and of the signature type. That it is the
digest of BIP 143, and how bytes parse, stay parameters, as in `Script.lean`.
-/
import GateProof.Tight

namespace Gate

/-! ### The bytes -/

/-- A push of data: the length in one byte up to 75 bytes, `OP_PUSHDATA1` up to 255, and
`OP_PUSHDATA2` above. -/
def pushData (b : Bytes) : Bytes :=
  if b.length < 76 then UInt8.ofNat b.length :: b
  else if b.length < 256 then 0x4c :: UInt8.ofNat b.length :: b
  else 0x4d :: UInt8.ofNat (b.length % 256) :: UInt8.ofNat (b.length / 256) :: b

/-- The bytes of a number, least significant first, at most `fuel` of them. -/
def leBytes : ℕ → ℕ → Bytes
  | 0, _ => []
  | fuel + 1, k => if k = 0 then [] else UInt8.ofNat (k % 256) :: leBytes fuel (k / 256)

/-- A number as a script number in its shortest form: a zero byte is added when the top bit of the
last byte is set, since that bit is the sign. -/
def numBytes (k : ℕ) : Bytes :=
  let d := leBytes 8 k
  match d.getLast? with
  | some t => if t.toNat ≥ 128 then d ++ [0] else d
  | none => []

/-- A push of a number: `OP_0`, `OP_1` to `OP_16`, or a push of its bytes. -/
def pushNum (k : ℕ) : Bytes :=
  if k = 0 then [0x00] else if k ≤ 16 then [UInt8.ofNat (0x50 + k)] else pushData (numBytes k)

/-- The bytes of an opcode. -/
def Op.bytes : Op → Bytes
  | .push b => pushData b
  | .num k => pushNum k
  | .dup => [0x76] | .drop => [0x75] | .twoDrop => [0x6d] | .over => [0x78] | .nop => [0x61]
  | .pick => [0x79] | .roll => [0x7a] | .min => [0xa3]
  | .size => [0x82] | .lessThanOrEqual => [0xa1] | .verify => [0x69]
  | .hash160 => [0xa9] | .equalVerify => [0x88]
  | .checkSigVerify => [0xad] | .checkSig => [0xac]
  | .codeSeparator _ => [0xab]

/-- The bytes of a run of opcodes. -/
def opsBytes (l : List Op) : Bytes := l.flatMap Op.bytes

/-- The table of a gate as the script holds it: banks of hashes behind nested `OP_IF`. A true item
of the witness leads to the first branch. -/
inductive Bank
  | leaf (hs : List Bytes)
  | node (hi lo : Bank)

/-- `OP_IF <hi> OP_ELSE <lo> OP_ENDIF`, and for a bank its hashes as pushes. -/
def Bank.bytes : Bank → Bytes
  | .leaf hs => opsBytes (hs.map Op.push)
  | .node hi lo => 0x63 :: (hi.bytes ++ 0x67 :: (lo.bytes ++ [0x68]))

/-- Every hash of the table. -/
def Bank.entries : Bank → List Bytes
  | .leaf hs => hs
  | .node hi lo => hi.entries ++ lo.entries

/-- Every bank has `m` hashes. -/
def Bank.Uniform (m : ℕ) : Bank → Prop
  | .leaf hs => hs.length = m
  | .node hi lo => hi.Uniform m ∧ lo.Uniform m

/-- A gate of the lock: its table, the number of hashes of a bank, and its byte limit. -/
structure BGate where
  bank : Bank
  m : ℕ
  cap : ℕ

/-- The opcodes of a gate between its table and its second separator: the pick, the drops, the
length test, and the two checks in front of the separator. -/
def BGate.ops1 (g : BGate) : List Op :=
  pickCoreTight g.m ++ (dropOps (g.m - 1) ++ (sizeCheck g.cap ++ checksTightX))

/-- The script code that a gate's first two checks sign, up to the end of the gate: everything
after its first separator. -/
def BGate.codeX (g : BGate) : Bytes :=
  g.bank.bytes ++ (opsBytes g.ops1 ++ 0xab :: opsBytes checksTightY)

/-- The script code that a gate's last two checks sign, up to the end of the gate: everything
after its second separator. -/
def BGate.codeY : Bytes := opsBytes checksTightY

/-- The bytes of a gate. -/
def BGate.bytes (g : BGate) : Bytes := 0xab :: g.codeX

/-- The bytes of a lock: its gates, then `tail`, which is the padding, the fresh key and
`OP_CHECKSIG`. -/
def lockBytes : List BGate → Bytes → Bytes
  | [], tail => tail
  | g :: gs, tail => g.bytes ++ lockBytes gs tail

/-- The bytes that do nothing in front of the fresh key, as `GateLock.fit_pad` writes them: none,
`OP_NOP`, or a push and `OP_DROP`. -/
inductive Pad
  | none
  | nop
  | pushDrop (b : Bytes)

def Pad.ops : Pad → List Op
  | .none => []
  | .nop => [Op.nop]
  | .pushDrop b => [Op.push b, Op.drop]

/-- The end of the script: the padding, the fresh key, `OP_CHECKSIG`. -/
def tailOps (pad : Pad) (fresh : Bytes) : List Op := pad.ops ++ [Op.push fresh, Op.checkSig]

/-- The whole script of a lock, as bytes. -/
def scriptBytes (gs : List BGate) (pad : Pad) (fresh : Bytes) : Bytes :=
  lockBytes gs (opsBytes (tailOps pad fresh))

/-! ### The meaning of the script on any stack -/

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-- The nested `OP_IF` of a table: each branch point takes one item from the stack and goes to the
first branch when it is true. Returns the hashes of the bank reached and the rest of the stack.
An empty stack at a branch point fails the script. -/
def Bank.select (E : Env n Ty) : Bank → List Bytes → Option (List Bytes × List Bytes)
  | .leaf hs, s => some (hs, s)
  | .node _ _, [] => none
  | .node hi lo, t :: s => if E.truthy t then hi.select E s else lo.select E s

/-- A gate, run where its first separator sets the script code to start at `posX` and its second
at `posMid`. The bank that the witness chooses pushes its hashes, last hash on top. -/
noncomputable def BGate.run (E : Env n Ty) (g : BGate) (posX posMid : ℕ) (st : State) :
    Option State :=
  (g.bank.select E st.stack).bind fun p =>
    (Gate.run E g.ops1 ⟨p.1.reverse ++ p.2, posX⟩).bind fun st' =>
      Gate.run E checksTightY ⟨st'.stack, posMid⟩

/-- Where the script code starts after a gate's second separator, when the gate starts at byte
`off` of the script: one byte for the first separator, the table, the opcodes up to the second
separator, and one byte for it. -/
def BGate.posMid (g : BGate) (off : ℕ) : ℕ :=
  off + 1 + (g.bank.bytes ++ opsBytes g.ops1).length + 1

/-- The gates of a lock, the first starting at byte `off`. Each separator sets the script code to
start at the byte after it. -/
noncomputable def runGates (E : Env n Ty) : List BGate → ℕ → State → Option State
  | [], _, st => some st
  | g :: gs, off, st =>
    (g.run E (off + 1) (g.posMid off) st).bind (runGates E gs (off + g.bytes.length))

/-- The lock accepts a witness stack: its gates and then its end leave exactly one true item. -/
def LockAccepts (E : Env n Ty) (gs : List BGate) (pad : Pad) (fresh : Bytes)
    (stack : List Bytes) : Prop :=
  ∃ x sep, (runGates E gs 0 ⟨stack, 0⟩).bind (run E (tailOps pad fresh)) = some ⟨[x], sep⟩ ∧
    E.truthy x = true

/-! ### Where the script code starts -/

theorem drop_length_succ {α : Type*} (pre : List α) (a : α) (rest : List α) :
    (pre ++ a :: rest).drop (pre.length + 1) = rest := by
  induction pre with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- After a gate's first separator the script code is the rest of the gate and all that follows. -/
theorem drop_posX (pre : Bytes) (g : BGate) (later : Bytes) :
    (pre ++ (g.bytes ++ later)).drop (pre.length + 1) = g.codeX ++ later := by
  have h : pre ++ (g.bytes ++ later) = pre ++ 0xab :: (g.codeX ++ later) := by simp [BGate.bytes]
  rw [h, drop_length_succ]

/-- After a gate's second separator the script code is its last two checks and all that
follows. -/
theorem drop_posMid (pre : Bytes) (g : BGate) (later : Bytes) :
    (pre ++ (g.bytes ++ later)).drop (g.posMid pre.length) = BGate.codeY ++ later := by
  have h : pre ++ (g.bytes ++ later) =
      (pre ++ 0xab :: (g.bank.bytes ++ opsBytes g.ops1)) ++ 0xab :: (BGate.codeY ++ later) := by
    simp [BGate.bytes, BGate.codeX, BGate.codeY]
  have hl : g.posMid pre.length = (pre ++ 0xab :: (g.bank.bytes ++ opsBytes g.ops1)).length + 1 := by
    simp [BGate.posMid]; omega
  rw [h, hl, drop_length_succ]

/-! ### From any stack -/

omit [Fact n.Prime] in
/-- What a bank selection returns: hashes of the table, as many as a bank has, and the stack with
the items it used taken from the top. -/
theorem Bank.select_spec (E : Env n Ty) (m : ℕ) :
    ∀ (b : Bank) (s hs rest : List Bytes), b.select E s = some (hs, rest) →
      (∀ h ∈ hs, h ∈ b.entries) ∧ (b.Uniform m → hs.length = m) ∧ ∃ sels, s = sels ++ rest
  | .leaf hs', s, hs, rest, h => by
    simp only [Bank.select, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun h hh => hh, fun hu => hu, [], rfl⟩
  | .node hi lo, [], hs, rest, h => by simp [Bank.select] at h
  | .node hi lo, t :: s, hs, rest, h => by
    simp only [Bank.select] at h
    by_cases ht : E.truthy t
    · rw [if_pos ht] at h
      obtain ⟨h1, h2, sels, rfl⟩ := Bank.select_spec E m hi s hs rest h
      exact ⟨fun x hx => List.mem_append_left _ (h1 x hx), fun hu => h2 hu.1, t :: sels, rfl⟩
    · rw [if_neg ht] at h
      obtain ⟨h1, h2, sels, rfl⟩ := Bank.select_spec E m lo s hs rest h
      exact ⟨fun x hx => List.mem_append_right _ (h1 x hx), fun hu => h2 hu.2, t :: sels, rfl⟩

/-- With fewer than two items under the index, the pick fails: `OP_PICK` reaches below the
stack. -/
theorem run_pickCoreTight_short (E : Env n Ty) (L : List Bytes) (hL : L ≠ [])
    (hm : L.length + 1 < 2 ^ 31) (a : Bytes)
    (tail : List Bytes) (htail : tail.length ≤ 1) (sep ka : ℕ) (hka : E.numOf a = some ka) :
    run E (pickCoreTight L.length) ⟨L ++ a :: tail, sep⟩ = none := by
  have hpos : 0 < L.length := List.length_pos_iff.mpr hL
  obtain ⟨k, hk⟩ : ∃ k, Nat.min ka (L.length - 1) = k := ⟨_, rfl⟩
  have hklt : k < L.length := by
    have : k ≤ L.length - 1 := hk ▸ Nat.min_le_right _ _
    omega
  have e1 : (L ++ a :: tail)[L.length]? = some a := by
    rw [List.getElem?_append_right (le_refl _)]; simp
  have e2 : (L ++ a :: tail).eraseIdx L.length = L ++ tail := by
    rw [List.eraseIdx_append_of_length_le (le_refl _)]; simp
  obtain ⟨hp, hhp⟩ : ∃ hp, L[k]? = some hp := ⟨L[k], List.getElem?_eq_getElem hklt⟩
  have e3 : (L ++ tail)[k]? = some hp := by rw [List.getElem?_append_left hklt, hhp]
  have e4 : (L ++ tail).eraseIdx k = L.eraseIdx k ++ tail :=
    List.eraseIdx_append_of_lt_length hklt _
  have hlen : (L.eraseIdx k).length = L.length - 1 := List.length_eraseIdx_of_lt hklt
  have e5 : (hp :: (L.eraseIdx k ++ tail))[L.length + 1]? = none := by
    apply List.getElem?_eq_none
    simp only [List.length_cons, List.length_append, hlen]
    omega
  have n0 := E.numOf_ofNum L.length (by omega)
  have n1 := E.numOf_ofNum (L.length - 1) (by omega)
  have nk := E.numOf_ofNum k (by omega)
  have n2 := E.numOf_ofNum (L.length + 1) hm
  simp only [pickCoreTight, run, stepOp, n0, n1, nk, n2, Option.bind_some, e1, Option.map_some,
    e2, hka, hk, e3, e4, e5, Option.map_none, Option.bind_none]

/-- With fewer than three items on the stack, the pick of a gate fails. -/
theorem run_tightPickOps_short (E : Env n Ty) (hs : List Bytes) (hne : hs ≠ [])
    (hm : hs.length + 1 < 2 ^ 31) (s : List Bytes) (hshort : s.length ≤ 2) (sep : ℕ) :
    run E (tightPickOps hs) ⟨s, sep⟩ = none := by
  have hL : hs.reverse ≠ [] := by simpa using hne
  match s, hshort with
  | [], _ =>
    unfold tightPickOps
    rw [run_append, run_pushes, Option.bind_some, run_append]
    have e1 : (hs.reverse ++ ([] : List Bytes))[hs.length]? = none := by
      apply List.getElem?_eq_none; simp
    simp only [pickCoreTight, run, stepOp, E.numOf_ofNum hs.length (by omega), Option.bind_some, e1,
      Option.map_none, Option.bind_none]
  | a :: tail, ht =>
    cases hka : E.numOf a with
    | none => exact run_tightPickOps_none E hs hm a tail sep hka
    | some ka =>
      unfold tightPickOps
      rw [run_append, run_pushes, Option.bind_some, run_append]
      have key := run_pickCoreTight_short E hs.reverse hL (by simpa using hm) a tail
        (by simpa using ht) sep ka hka
      rw [List.length_reverse] at key
      rw [key, Option.bind_none]

/-- **The pick, from any stack.** If the pick of a gate goes through, the stack under the hashes
is an index, then `B`, then the opening `H`; the index is a number; and the hash of `H` is the
entry of the bank that the index names. -/
theorem pick_from_any (E : Env n Ty) (hs : List Bytes) (hne : hs ≠ [])
    (hm : hs.length + 1 < 2 ^ 31) (s : List Bytes)
    (sep : ℕ) (st : State) (h : run E (tightPickOps hs) ⟨s, sep⟩ = some st) :
    ∃ a B H rest ka, s = a :: B :: H :: rest ∧ E.numOf a = some ka ∧
      hs.reverse[Nat.min ka (hs.length - 1)]? = some (E.hash160 H) ∧ st = ⟨B :: H :: rest, sep⟩ := by
  match s with
  | [] => rw [run_tightPickOps_short E hs hne hm [] (by simp)] at h; exact absurd h (by simp)
  | [a] => rw [run_tightPickOps_short E hs hne hm [a] (by simp)] at h; exact absurd h (by simp)
  | [a, B] => rw [run_tightPickOps_short E hs hne hm [a, B] (by simp)] at h; exact absurd h (by simp)
  | a :: B :: H :: rest =>
    cases hka : E.numOf a with
    | none => rw [run_tightPickOps_none E hs hm a _ sep hka] at h; exact absurd h (by simp)
    | some ka =>
      rw [run_tightPickOps E hs hne hm a B H rest sep ka hka] at h
      by_cases c : hs.reverse[Nat.min ka (hs.length - 1)]? = some (E.hash160 H)
      · rw [if_pos c] at h
        exact ⟨a, B, H, rest, ka, rfl, hka, c, (Option.some.inj h).symm⟩
      · rw [if_neg c] at h; exact absurd h (by simp)

/-- **The length test, from any stack.** If it goes through, the stack has a fourth item, that
item has at most `cap` bytes, and the stack is unchanged. -/
theorem sizeCheck_from_any (E : Env n Ty) (cap : ℕ) (hcap : cap < 2 ^ 31) (s : List Bytes)
    (sep : ℕ) (st : State)
    (h : run E (sizeCheck cap) ⟨s, sep⟩ = some st) :
    ∃ x0 x1 x2 T rest, s = x0 :: x1 :: x2 :: T :: rest ∧ T.length ≤ cap ∧ st = ⟨s, sep⟩ := by
  match s with
  | [] => simp [sizeCheck, run, stepOp, E.numOf_ofNum 3 (by norm_num)] at h
  | [_] => simp [sizeCheck, run, stepOp, E.numOf_ofNum 3 (by norm_num)] at h
  | [_, _] => simp [sizeCheck, run, stepOp, E.numOf_ofNum 3 (by norm_num)] at h
  | [_, _, _] => simp [sizeCheck, run, stepOp, E.numOf_ofNum 3 (by norm_num)] at h
  | x0 :: x1 :: x2 :: T :: rest =>
    rw [run_sizeCheck E cap hcap] at h
    by_cases c : T.length ≤ cap
    · rw [if_pos c] at h
      exact ⟨x0, x1, x2, T, rest, rfl, c, (Option.some.inj h).symm⟩
    · rw [if_neg c] at h; exact absurd h (by simp)

/-- A gate as `gate_lock.py` builds it, with numbers that Bitcoin reads: every bank has `m`
hashes, `m` is at least 1, and `m + 1` and the byte limit are below 2^31. A script is at most
10,000 bytes, so the last two hold for every script that Bitcoin runs. -/
def BGate.Valid (g : BGate) : Prop :=
  g.bank.Uniform g.m ∧ 1 ≤ g.m ∧ g.m + 1 < 2 ^ 31 ∧ g.cap < 2 ^ 31

/-- What a gate asks of its items, for the positions of its two separators: the opening hashes to
an entry of the gate's table, `T` is within the gate's limit, and the four checks succeed. -/
def BGateOK (E : Env n Ty) (g : BGate) (posX posMid : ℕ) (w : GateItems) : Prop :=
  (∃ h ∈ g.bank.entries, h = E.hash160 w.H) ∧ w.T.length ≤ g.cap ∧
    (CheckSig E posX w.H w.A ∧ CheckSig E posX w.T w.B) ∧
    (CheckSig E posMid w.H w.B ∧ CheckSig E posMid w.T w.A)

/-- **One gate, from any stack.** If a gate goes through, the stack is the items that chose the
bank, then the gate's five items, then a rest that the gate leaves; and the gate's conditions
hold. -/
theorem BGate.run_sound (E : Env n Ty) (g : BGate) (hg : g.Valid)
    (posX posMid : ℕ) (s : List Bytes) (sep : ℕ) (st' : State)
    (h : g.run E posX posMid ⟨s, sep⟩ = some st') :
    ∃ sels w rest, s = sels ++ w.index :: w.B :: w.H :: w.A :: w.T :: rest ∧
      BGateOK E g posX posMid w ∧ st' = ⟨rest, posMid⟩ := by
  obtain ⟨hU, hm, hsz, hcap31⟩ := hg
  unfold BGate.run at h
  cases hsel : g.bank.select E s with
  | none => rw [hsel] at h; exact absurd h (by simp)
  | some p =>
    obtain ⟨hs, s2⟩ := p
    obtain ⟨hsub, hlen, sels, rfl⟩ := Bank.select_spec E g.m g.bank s hs s2 hsel
    have hlen := hlen hU
    have hne : hs ≠ [] := by
      intro h0; rw [h0] at hlen; simp at hlen; omega
    rw [hsel] at h
    simp only [Option.bind_some] at h
    -- the opcodes up to the second separator: the pick with its drops, then the rest
    have hops : Gate.run E g.ops1 ⟨hs.reverse ++ s2, posX⟩ =
        (Gate.run E (tightPickOps hs) ⟨s2, posX⟩).bind
          (Gate.run E (sizeCheck g.cap ++ checksTightX)) := by
      unfold BGate.ops1 tightPickOps
      rw [← hlen, ← List.append_assoc, run_append, run_append (a := hs.map Op.push), run_pushes,
        Option.bind_some]
    rw [hops] at h
    cases h1 : Gate.run E (tightPickOps hs) ⟨s2, posX⟩ with
    | none => rw [h1] at h; exact absurd h (by simp)
    | some st1 =>
      obtain ⟨a, B, H, rest2, ka, rfl, -, hentry, rfl⟩ := pick_from_any E hs hne (by omega) s2 posX st1 h1
      rw [h1] at h
      simp only [Option.bind_some] at h
      rw [run_append] at h
      cases h2 : Gate.run E (sizeCheck g.cap) ⟨B :: H :: rest2, posX⟩ with
      | none => rw [h2] at h; exact absurd h (by simp)
      | some st2 =>
        obtain ⟨x0, x1, x2, T, rest, hshape, hcap, rfl⟩ :=
          sizeCheck_from_any E g.cap hcap31 _ posX st2 h2
        simp only [List.cons.injEq] at hshape
        obtain ⟨rfl, rfl, rfl⟩ := hshape
        rw [h2] at h
        simp only [Option.bind_some] at h
        rw [run_checksTightX] at h
        by_cases c3 : CheckSig E posX H x2 ∧ CheckSig E posX T B
        swap
        · rw [if_neg c3] at h; exact absurd h (by simp)
        rw [if_pos c3] at h
        simp only [Option.bind_some] at h
        rw [run_checksTightY] at h
        by_cases c4 : CheckSig E posMid H B ∧ CheckSig E posMid T x2
        swap
        · rw [if_neg c4] at h; exact absurd h (by simp)
        rw [if_pos c4] at h
        refine ⟨sels, ⟨T, x2, H, B, a⟩, rest, rfl, ⟨⟨E.hash160 H, ?_, rfl⟩, hcap, c3, c4⟩,
          (Option.some.inj h).symm⟩
        exact hsub _ (List.mem_reverse.mp (List.mem_of_getElem? hentry))

/-- The gates of a lock went through, from byte `off` on: the stack is laid out gate by gate, each
gate's conditions hold for the positions of its own separators, and `rest` is left. -/
inductive GatesRun (E : Env n Ty) : ℕ → List BGate → List Bytes → List GateItems → List Bytes → Prop
  | nil (off : ℕ) (s : List Bytes) : GatesRun E off [] s [] s
  | cons {off : ℕ} {g : BGate} {gs : List BGate} {s s1 s2 sels : List Bytes} {w : GateItems}
      {ws : List GateItems} :
      s = sels ++ w.index :: w.B :: w.H :: w.A :: w.T :: s1 →
      BGateOK E g (off + 1) (g.posMid off) w →
      GatesRun E (off + g.bytes.length) gs s1 ws s2 →
      GatesRun E off (g :: gs) s (w :: ws) s2

/-- Where the script code starts after the last separator of a row of gates. -/
def lastPos : ℕ → List BGate → ℕ → ℕ
  | _, [], sep => sep
  | off, g :: gs, _ => lastPos (off + g.bytes.length) gs (g.posMid off)

/-- **The gates, from any stack.** -/
theorem runGates_sound (E : Env n Ty) :
    ∀ (gs : List BGate) (off : ℕ) (s : List Bytes) (sep : ℕ) (st' : State),
      (∀ g ∈ gs, g.Valid) → runGates E gs off ⟨s, sep⟩ = some st' →
      ∃ ws, GatesRun E off gs s ws st'.stack ∧ st'.sep = lastPos off gs sep
  | [], off, s, sep, st', _, h => by
    simp only [runGates, Option.some.injEq] at h
    subst h
    exact ⟨[], GatesRun.nil off s, rfl⟩
  | g :: gs, off, s, sep, st', hv, h => by
    simp only [runGates] at h
    cases h1 : g.run E (off + 1) (g.posMid off) ⟨s, sep⟩ with
    | none => rw [h1] at h; exact absurd h (by simp)
    | some st1 =>
      obtain ⟨sels, w, rest, hs, hok, rfl⟩ := g.run_sound E (hv g List.mem_cons_self)
        _ _ s sep st1 h1
      rw [h1] at h
      simp only [Option.bind_some] at h
      obtain ⟨ws, hrun, hsep⟩ := runGates_sound E gs _ rest _ st'
        (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg')) h
      exact ⟨w :: ws, GatesRun.cons hs hok hrun, hsep⟩

theorem run_pad (E : Env n Ty) (pad : Pad) (st : State) : run E pad.ops st = some st := by
  cases pad <;> simp [Pad.ops, run, stepOp]

/-- **The lock as emitted, from any witness.** If the lock accepts a witness stack, whatever it
holds, then the stack is the items of the gates in order with the last signature at the bottom,
every gate's opening hashes to an entry of that gate's table, every `T` is within its gate's
limit, the four checks of every gate hold at the positions of that gate's separators, and the last
signature verifies under the fresh key. -/
theorem lock_sound (E : Env n Ty) (gs : List BGate) (pad : Pad) (fresh : Bytes)
    (stack : List Bytes) (hv : ∀ g ∈ gs, g.Valid)
    (hacc : LockAccepts E gs pad fresh stack) :
    ∃ ws last, GatesRun E 0 gs stack ws [last] ∧ CheckSig E (lastPos 0 gs 0) last fresh := by
  obtain ⟨x, sep, hrun, hx⟩ := hacc
  cases h1 : runGates E gs 0 ⟨stack, 0⟩ with
  | none => rw [h1] at hrun; exact absurd hrun (by simp)
  | some st1 =>
    obtain ⟨ws, hgates, hsep⟩ := runGates_sound E gs 0 stack 0 st1 hv h1
    rw [h1] at hrun
    simp only [Option.bind_some, tailOps] at hrun
    rw [run_append, run_pad, Option.bind_some] at hrun
    obtain ⟨s1, sep1⟩ := st1
    simp only at hgates hsep
    match s1, hrun with
    | [], hrun => simp [run, stepOp] at hrun
    | last :: rest, hrun =>
      simp only [run, stepOp, Option.bind_some, Option.some.injEq, State.mk.injEq,
        List.cons.injEq] at hrun
      obtain ⟨⟨hval, rfl⟩, -⟩ := hrun
      refine ⟨ws, last, hgates, ?_⟩
      rw [← hsep]
      by_contra hc
      rw [if_neg hc] at hval
      rw [← hval, E.truthy_zero] at hx
      exact absurd hx (by simp)

end Gate
