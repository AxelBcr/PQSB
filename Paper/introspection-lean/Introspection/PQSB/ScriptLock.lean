import Introspection.PQSB.ScriptBasic

/-! The two PQSB lock scripts as functions of their public data, and their bytes.

    * `segwitLock p pub lims c`: `p2wsh_pins.script_of(coms, pub, limits, k)` with `gates=True`
      (`qsb2/p2wsh_pins.py`), the P2WSH lock of PQSB-segwit and of the Favilla KEY
      (`pqv.c`, `build_script`, the same layout): the `n` commitments `C_j = p (j - 1)`, the
      ordinary key `pub`, the length `lims[i]` of `T` at position `i`, the first `c` positions
      pinned. The depths are the closed forms of the layout's stack model (paper, Appendix
      `app:script`).
    * `legacyLock L pub J p`: `legacy_four.Lock._layout` (`qsb2/legacy_four.py`), the bare
      scriptPubKey of PQSB-legacy: `legacyPrefix`, through repetition 0's scalar check, in
      closed form, then `legacyRest`, the rest of `_layout` computed by the same model of the
      stack as labels. Entry `e` of `p` is scalar `j` of vector `i` for
      `e = N 0 + ... + N (i - 1) + j`, then list entry `e' + 1` for `e = S + e'`, as in the
      at-rest theorems (`Layout.lean`: scalar entries first).

    `Op.code` and `serialize` give the bytes, as `script.push` and `script.num` write them. The
    script `scripts/script_bytes.py` compares them with the Python builders for every level of
    `LEVELS` and the deployed 91-bit layout, and runs `run` on an honest stack of each level (a
    toy oracle, signature checks that pass), which must accept; it also compares them with the
    lock scripts of the mainnet spends (`scripts/script_bytes_mainnet.json`). `ofHex` and
    `toHex` serve it. -/
namespace Introspection.PQSB.Script

/-! ## Bytes of a script -/

/-- `script.push`: `OP_0`, a direct push, `OP_PUSHDATA1` or `OP_PUSHDATA2`. -/
def pushCode (b : Bytes) : List Byte :=
  let n := b.val.length
  if n = 0 then [byte 0]
  else if n ≤ 75 then byte n :: b.val
  else if n ≤ 255 then [byte 0x4c, byte n] ++ b.val
  else [byte 0x4d, byte n, byte (n / 256)] ++ b.val

/-- The bytes of an opcode (`script.py` and Bitcoin Core's `script.h`). -/
def Op.code : Op → List Byte
  | .push b => pushCode b
  | .small i => [byte (0x51 + i.val)]
  | .depth => [byte 0x74]
  | .drop => [byte 0x75]
  | .twoDrop => [byte 0x6d]
  | .dup => [byte 0x76]
  | .twoDup => [byte 0x6e]
  | .over => [byte 0x78]
  | .pick => [byte 0x79]
  | .roll => [byte 0x7a]
  | .min => [byte 0xa3]
  | .add => [byte 0x93]
  | .size => [byte 0x82]
  | .equal => [byte 0x87]
  | .equalVerify => [byte 0x88]
  | .verify => [byte 0x69]
  | .sha1 => [byte 0xa7]
  | .sha256 => [byte 0xa8]
  | .ripemd160 => [byte 0xa6]
  | .hash160 => [byte 0xa9]
  | .codeSep => [byte 0xab]
  | .checkSig => [byte 0xac]
  | .checkSigVerify => [byte 0xad]
  | .checkMultiSig => [byte 0xae]
  | .checkMultiSigVerify => [byte 0xaf]
  | .threeDup => [byte 0x6f]
  | .sub => [byte 0x94]
  | .abs => [byte 0x90]

def serialize (ops : List Op) : List Byte := ops.flatMap Op.code

/-- A hexadecimal digit. -/
def hexVal (c : Char) : ℕ :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0

def hexBytes : List Char → List Byte
  | a :: b :: rest => byte (16 * hexVal a + hexVal b) :: hexBytes rest
  | _ => []

/-- Bytes from lowercase hexadecimal, cut to 520 bytes. -/
def ofHex (s : String) : Bytes := Bytes.ofList (hexBytes s.toList)

def hexDigit (n : ℕ) : Char := "0123456789abcdef".toList.getD n '0'

def toHex (l : List Byte) : String :=
  String.ofList (l.flatMap fun b => [hexDigit (b.val / 16), hexDigit (b.val % 16)])

/-! ## PQSB-segwit -/

/-- Position `j` for `n` commitments and `c` pins. A pinned position (`j < c`) copies its
    index, takes its commitment out of the pool and checks the HASH160 of its opening, then
    takes the index, adds `j`, takes the pin's commitment and checks RIPEMD160 of its tag. A
    later position takes its index and its commitment and checks its opening. -/
def segwitPos (n c j : ℕ) : List Op :=
  if j < c then
    [numOp (n + 2 * j), .pick, .roll, numOp (n + 2 * j + 2), .pick, .hash160, .equalVerify,
      numOp (n + 2 * j - 1), .roll] ++ (if j = 0 then [] else [numOp j, .add]) ++
      [.roll, numOp (n + 2 * j + 3), .roll, .ripemd160, .equalVerify]
  else
    [numOp (n + 3 * j - c), .roll, .roll, numOp (n + 3 * j - c + 1), .pick, .hash160,
      .equalVerify]

/-- The four signature checks of a position, `T` of exact length `lim`. -/
def segwitGate (lim : ℕ) : List Op :=
  [.over, numOp 3, .pick, .checkSigVerify, numOp 3, .pick, .size, numOp lim, .equalVerify,
    .over, .checkSigVerify, .codeSep, .checkSigVerify, .checkSigVerify]

/-- The P2WSH lock of PQSB-segwit: the pool `C_n, ..., C_1` (`C_1` on top), the positions,
    the drops of the `n - h - c` commitments left, the gates, the ordinary key.

    It assumes `c ≤ h` (every pin is a position), as every layout has. For `c > h` it is not
    `p2wsh_pins.script_of`, which pins only the `h` positions and drops `n - 2h` commitments
    where this definition drops `n - h - c`. -/
def segwitLock {n : ℕ} (p : Fin n → Bytes) (pub : Bytes) (lims : List ℕ) (c : ℕ) : List Op :=
  pushes (List.ofFn p) ++ (List.range lims.length).flatMap (segwitPos n c) ++
    List.replicate ((n - lims.length - c) / 2) .twoDrop ++
    List.replicate ((n - lims.length - c) % 2) .drop ++
    lims.flatMap segwitGate ++ [.push pub, .checkSig]

/-- The first position, pinned: its first ten opcodes, then the rest of the lock. -/
theorem segwitLock_eq {n c : ℕ} (p : Fin n → Bytes) (pub : Bytes) (lims : List ℕ)
    (hc : 0 < c) (hh : 0 < lims.length) :
    ∃ rest, segwitLock p pub lims c = pushes (List.ofFn p) ++
      ([numOp n, .pick, .roll, numOp (n + 2), .pick, .hash160, .equalVerify, numOp (n - 1),
        .roll, .roll] ++ rest) := by
  obtain ⟨h, hh'⟩ : ∃ h, lims.length = h + 1 := ⟨lims.length - 1, by omega⟩
  refine ⟨[numOp (n + 3), .roll, .ripemd160, .equalVerify] ++
    (List.range h).flatMap (fun j => segwitPos n c (j + 1)) ++
    List.replicate ((n - lims.length - c) / 2) .twoDrop ++
    List.replicate ((n - lims.length - c) % 2) .drop ++
    lims.flatMap segwitGate ++ [.push pub, .checkSig], ?_⟩
  simp only [segwitLock, hh', List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    segwitPos, hc, ↓reduceIte, Nat.mul_zero, Nat.add_zero, List.append_assoc]
  rfl

/-! ## PQSB-legacy -/

/-- A PQSB-legacy layout (`legacy_four.LEVELS`): `D i`, the exact length of `T` in repetition
    `i`; `t i`, the list entries that repetition `i + 1` opens; `N i`, the scalars of vector
    `i`; `K`, the list entries. -/
structure Legacy where
  D : Fin 4 → ℕ
  t : Fin 3 → ℕ
  N : Fin 4 → ℕ
  K : ℕ

/-- The scalar entries. -/
def Legacy.S (L : Legacy) : ℕ := L.N 0 + L.N 1 + L.N 2 + L.N 3

/-- The scriptSig items: three groups of `5 + 3 t_i`, then six. -/
def Legacy.items (L : Legacy) : ℕ := 21 + 3 * (L.t 0 + L.t 1 + L.t 2)

/-- The start of `_layout`: the item count, the co-signature, repetition 0's four checks and
    its size check, its `N0` scalar commitments `P0`, and its selection
    `<N0 + 2> OP_ROLL <N0 - 1> OP_MIN OP_ROLL <N0 + 1> OP_PICK OP_SHA1 OP_EQUALVERIFY`
    (`_select_scalar`): the clamp `N0 - 1` lets the index reach `P0` only. -/
def legacyPrefix (items D0 : ℕ) (pub : Bytes) {N0 : ℕ} (P0 : Fin N0 → Bytes) : List Op :=
  [.depth, numOp items, .equalVerify, .push pub, .checkSigVerify,
    numOp 3, .pick, .over, .checkSigVerify,
    .over, .size, numOp D0, .equalVerify,
    numOp 3, .pick, .checkSigVerify,
    .codeSep, .checkSigVerify, .twoDup, .checkSigVerify] ++
  pushes (List.ofFn P0) ++
  [numOp (N0 + 2), .roll, numOp (N0 - 1), .min, .roll, numOp (N0 + 1), .pick, .sha1, .equalVerify]

/-- The labels of `legacy.py`'s `_Stack`; `copy` for every item that no depth names. -/
inductive Label
  | mi (i : ℕ) | S (i : ℕ) | T (i : ℕ) | A (i : ℕ) | B (i : ℕ)
  | pub (i k : ℕ) | opn (i k : ℕ) | idx (i k : ℕ)
  | P (i j : ℕ) | floor | J (e : ℕ) | C (e : ℕ) | copy
  deriving DecidableEq

/-- The model of the stack (labels, top first) and the opcodes written so far. -/
abbrev Build := StateM (List Label × List Op)

def emit (o : List Op) : Build Unit := modify fun x => (x.1, x.2 ++ o)
def lpush (x : Label) : Build Unit := modify fun y => (x :: y.1, y.2)
def lpop (n : ℕ) : Build Unit := modify fun y => (y.1.drop n, y.2)
def ldepth (x : Label) : Build ℕ := return (← get).1.idxOf x

def lroll (x : Label) : Build ℕ := do
  let d ← ldepth x
  modify fun y => (x :: y.1.eraseIdx d, y.2)
  return d

def lpick (x : Label) : Build ℕ := do
  let d ← ldepth x
  lpush .copy
  return d

/-- `_select_scalar` for repetition `i ≥ 1`, vector `i` of `Ni` scalars, the honest choice 0
    (the bytes do not depend on the choice). -/
def selScalar (i Ni : ℕ) : Build Unit := do
  let d ← lroll (.mi i)
  emit [numOp d, .roll]
  let c := ((← get).1.drop 1).idxOf (.P i (Ni - 1))
  emit [numOp c, .min]
  lpop 1
  emit [.roll]
  let _ ← lroll (.P i 0)
  let d ← lpick (.S i)
  emit [numOp d, .pick, .sha1, .equalVerify]
  lpop 2

/-- The hashes that repetition `i` applies to a list opening. -/
def openOps : ℕ → List Op
  | 1 => [.sha256, .hash160]
  | 2 => [.hash160]
  | _ => [.ripemd160]

/-- The labels after `legacyPrefix`, top first, for the honest choice 0 of repetition 0. -/
def Legacy.start (L : Legacy) : List Label :=
  (List.range (L.N 0 - 1)).map (fun j => .P 0 (j + 1)) ++ [.B 0, .S 0] ++
    ([1, 2, 3].flatMap fun i =>
      let t := if h : i - 1 < 3 then L.t ⟨i - 1, h⟩ else 0
      ((List.range t).reverse.map (.idx i)) ++ ((List.range t).reverse.map (.opn i)) ++
        ((List.range t).reverse.map (.pub i)) ++ [.B i, .A i, .T i, .S i, .mi i])

/-- The rest of `_layout` after repetition 0's selection, for the honest choice of
    `build()`: subsets `1..t1`, `t1+1..t1+t2`, then the next `t3`. -/
def Legacy.restB (L : Legacy) (J : Fin L.K → Bytes)
    (p : Fin (L.S + L.K) → Bytes) : Build Unit := do
  let pAt := fun m => if h : m < L.S + L.K then p ⟨m, h⟩ else empty
  let JAt := fun m => if h : m < L.K then J ⟨m, h⟩ else empty
  let N := fun i => if h : i < 4 then L.N ⟨i, h⟩ else 0
  let t := fun i => if h : i - 1 < 3 then L.t ⟨i - 1, h⟩ else 0
  let D := fun i => if h : i < 4 then L.D ⟨i, h⟩ else 0
  let off := fun i => ((List.range i).map N).sum
  for i in [3, 2, 1] do
    for j in (List.range (N i)).reverse do
      emit [.push (pAt (off i + j))]
      lpush (.P i j)
  emit [.push (Bytes.ofList [byte 0x42])]
  lpush .floor
  for e in (List.range L.K).reverse do
    emit [.push (JAt e)]
    lpush (.J (e + 1))
    emit [.push (pAt (L.S + e))]
    lpush (.C (e + 1))
  for i in [1, 2, 3] do
    selScalar i (N i)
    emit [.push empty]
    lpush .copy
    let d ← lpick (.S i)
    emit [numOp d, .pick]
    let g := ((List.range (i - 1)).map fun i' => t (i' + 1)).sum
    for k in List.range (t i) do
      let d ← lroll (.idx i k)
      emit [numOp d, .roll, .dup, .pick]
      lpush .copy
      let d ← lroll (.opn i k)
      emit ([numOp d, .roll] ++ openOps i ++ [.equalVerify, .roll])
      lpop 3
      let _ ← lroll (.J (g + k + 1))
      modify fun y => (.copy :: y.1.drop 1, y.2)
    let d ← lpick (.T i)
    emit [numOp d, .pick, .size, numOp (D i), .equalVerify, numOp (t i + 2)]
    lpush .copy
    let d ← lpick (.A i)
    emit [numOp d, .pick]
    for k in List.range (t i) do
      let d ← lroll (.pub i k)
      emit [numOp d, .roll]
    let d ← lpick (.B i)
    emit [numOp d, .pick, numOp (t i + 2), .checkMultiSigVerify]
    lpush .copy
    lpop (2 * t i + 7)
  for i in [1, 2, 3] do
    emit [.codeSep]
    for x in [Label.T i, .A i, .S i, .B i] do
      let d ← lroll x
      emit [numOp d, .roll]
    emit [.checkSigVerify, if i = 3 then .checkSig else .checkSigVerify]
    lpop 4

def legacyRest (L : Legacy) (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) : List Op :=
  ((L.restB J p).run (L.start, [])).2.2

/-- Repetition 0's scalar commitments: the first `N 0` entries. -/
def Legacy.P0 (L : Legacy) (p : Fin (L.S + L.K) → Bytes) : Fin (L.N 0) → Bytes :=
  fun j => p ⟨j, by have := j.isLt; unfold Legacy.S; omega⟩

/-- The bare scriptPubKey of PQSB-legacy. -/
def legacyLock (L : Legacy) (pub : Bytes) (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) :
    List Op :=
  legacyPrefix L.items (L.D 0) pub (L.P0 p) ++ legacyRest L J p

end Introspection.PQSB.Script
