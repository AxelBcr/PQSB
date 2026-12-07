/-
The lock with pins given as bytes.

`parse` of `XParse.lean` knows the opcodes of the model and no others. The picks of the lock with
pins have two more, `OP_ADD` (0x93) and `OP_RIPEMD160` (0xa6). `pparse` reads the picks as a list
of `POp` up to the first `OP_OVER` (0x78), with which the first gate starts and which the picks do
not use, and hands the rest to `parse`. That leaves `parse` and every theorem about it as they are.

* `pparse_bytes`: what `pparse` returns has the bytes that were given.
* `prun_norm`: the picks in the form that the parser returns run as the picks of the model, when a
  number that the script pushes is the bytes of that number (`NumberBytes`).
* `pin_bytes_sound`, `pin_bytes_chain`: a lock with pins given as bytes that `pparse` reads as its
  script. Every witness that the bytes accept is as `pinlock_sound` says; for a chain, the `h + 1`
  script codes are pairwise different and gate `i` takes the places `i` and `i + 1`.
-/
import GateProof.Pins

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### The parser of the picks -/

/-- One opcode of the picks: `OP_ADD`, `OP_RIPEMD160`, or an opcode of the model that is no
branch, read by `readOp`. -/
def readPOp (b : UInt8) (rest : Bytes) : Option (POp × Bytes) :=
  if b = 0x93 then some (.add, rest)
  else if b = 0xa6 then some (.ripemd160, rest)
  else
    match readOp b rest with
    | some (.base o, r) => some (.base o, r)
    | _ => none

theorem readPOp_bytes {b : UInt8} {rest : Bytes} {o : POp} {r : Bytes}
    (h : readPOp b rest = some (o, r)) : b :: rest = o.bytes ++ r := by
  unfold readPOp at h
  by_cases h1 : b = 0x93
  · rw [if_pos h1] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst h1
    rfl
  rw [if_neg h1] at h
  by_cases h2 : b = 0xa6
  · rw [if_pos h2] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst h2
    rfl
  rw [if_neg h2] at h
  cases hr : readOp b rest with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some p =>
    obtain ⟨xo, r'⟩ := p
    rw [hr] at h
    cases xo with
    | base o' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact readOp_bytes hr
    | _ => exact absurd h (by simp)

/-- The picks, up to the first `OP_OVER` or the end. -/
def pparseSeq : ℕ → Bytes → Option (List POp × Bytes)
  | 0, _ => none
  | _ + 1, [] => some ([], [])
  | fuel + 1, b :: rest =>
    if b = 0x78 then some ([], b :: rest)
    else
      match readPOp b rest with
      | some (o, r) => (pparseSeq fuel r).map fun x => (o :: x.1, x.2)
      | none => none

/-- **A lock with pins from its bytes:** the picks, then the rest as `parse` reads it. -/
def pparse (b : Bytes) : Option (List POp × Prog) :=
  match pparseSeq (b.length + 1) b with
  | some (pre, rest) => (parse rest).map fun P => (pre, P)
  | none => none

theorem pparseSeq_bytes : ∀ (fuel : ℕ) (b : Bytes) (pre : List POp) (rest : Bytes),
    pparseSeq fuel b = some (pre, rest) → b = pre.flatMap POp.bytes ++ rest
  | 0, _, _, _, h => by simp [pparseSeq] at h
  | _ + 1, [], pre, rest, h => by
    simp only [pparseSeq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | fuel + 1, b :: r, pre, rest, h => by
    simp only [pparseSeq] at h
    split_ifs at h with h78
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · cases hr : readPOp b r with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some p =>
        obtain ⟨o, r'⟩ := p
        rw [hr] at h
        obtain ⟨⟨pre', rest'⟩, hs, hx⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        rw [readPOp_bytes hr, pparseSeq_bytes fuel r' pre' _ hs]
        simp

/-- **What `pparse` reads is what the model writes.** -/
theorem pparse_bytes {b : Bytes} {pre : List POp} {P : Prog} (h : pparse b = some (pre, P)) :
    pre.flatMap POp.bytes ++ P.bytes = b := by
  unfold pparse at h
  cases hs : pparseSeq (b.length + 1) b with
  | none => rw [hs] at h; exact absurd h (by simp)
  | some p =>
    obtain ⟨pre', rest⟩ := p
    rw [hs] at h
    obtain ⟨P', hP, hx⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    rw [parse_bytes hP]
    exact (pparseSeq_bytes _ b pre' rest hs).symm

/-! ### The form that the parser returns -/

/-- A number is `OP_1` to `OP_16`, or a push of its bytes, as `XOp.norm`. -/
def POp.norm : POp → POp
  | .base (.num k) => if 1 ≤ k ∧ k ≤ 16 then .base (.num k) else .base (.push (numBytes k))
  | o => o

theorem POp.norm_bytes (o : POp) : o.norm.bytes = o.bytes := by
  have := XOp.norm_bytes
  cases o with
  | base o =>
    have h := this (.base o)
    cases o with
    | num k =>
      simp only [POp.norm, XOp.norm, XOp.bytes] at h ⊢
      split_ifs at h ⊢ <;> simp_all [POp.bytes]
    | _ => rfl
  | add => rfl
  | ripemd160 => rfl

theorem pstep_norm (E : Env n Ty) (rip : Bytes → Bytes) (hnum : NumberBytes E) (o : POp)
    (st : State) : pstep E rip o.norm st = pstep E rip o st := by
  cases o with
  | base o =>
    cases o with
    | num k =>
      simp only [POp.norm]
      split_ifs
      · rfl
      · simp [pstep, stepOp, hnum k]
    | _ => rfl
  | add => rfl
  | ripemd160 => rfl

theorem prun_norm (E : Env n Ty) (rip : Bytes → Bytes) (hnum : NumberBytes E) (ops : List POp)
    (st : State) : prun E rip (ops.map POp.norm) st = prun E rip ops st := by
  induction ops generalizing st with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, prun, pstep_norm E rip hnum]
    cases pstep E rip o st with
    | none => rfl
    | some st' => simpa using ih st'

theorem norm_flatMap_bytes (ops : List POp) :
    (ops.map POp.norm).flatMap POp.bytes = ops.flatMap POp.bytes := by
  induction ops with
  | nil => rfl
  | cons o os ih => simp [POp.norm_bytes, ih]

/-! ### A lock with pins given as bytes -/

/-- The script read by `pparse` from the bytes `b` accepts the witness `w`: the picks run, then
the rest from the byte where it starts, and exactly one true item is left. -/
def PinBytesAccept (E : Env n Ty) (rip : Bytes → Bytes) (b : Bytes) (w : List Bytes) : Prop :=
  ∃ pre P, pparse b = some (pre, P) ∧ ∃ s1, prun E rip pre ⟨w, 0⟩ = some s1 ∧
    ∃ x alt sep, xrun E P (pre.flatMap POp.bytes).length ⟨s1.stack, [], s1.sep⟩ =
      some ⟨[x], alt, sep⟩ ∧ E.truthy x = true

/-- **A lock with pins, given as bytes.** `pparse` reads the bytes `b` as the script of `L`. Then
`b` is that script, and every witness that the script read from `b` accepts is as `pinlock_sound`
says, under contract 3's companion `NumberBytes`, contracts 4 and 5, and the first three
contracts as every statement about a script. -/
theorem pin_bytes_sound (E : Env n Ty) (rip : Bytes → Bytes) (hnumb : NumberBytes E)
    (hlong : LongNumberContract E) (hkeylen : KeyLengthContract E) (L : PinLock) (b : Bytes)
    (hparse : pparse b = some (L.prefixOps.map POp.norm, L.rest.norm)) (hL : L.Valid)
    (h20 : ∀ c ∈ L.pool, c.length = 20) (w : List Bytes) (hacc : PinBytesAccept E rip b w) :
    L.bytes = b ∧ ∃ idx tags ds rs last left sepEnd, w = pflat L.k 0 idx tags rs ++ [last] ∧
      idx.length = L.gates.length ∧ tags.length = L.k ∧
      List.Forall₂ (fun x d => E.numOf x = some d) idx ds ∧
      pinRun L.k 0 L.pool.reverse ds =
        some (rs.map fun r => E.hash160 r.H, tags.map rip, left) ∧
      ((rs.map fun r => E.hash160 r.H) ++ tags.map rip ++ left).Perm L.pool ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh := by
  have hb : L.bytes = b := by
    have := pparse_bytes hparse
    rw [norm_flatMap_bytes, Prog.norm_bytes] at this
    exact this
  refine ⟨hb, ?_⟩
  obtain ⟨pre, P, hpp, s1, hs1, x, alt, sep, hrun, hx⟩ := hacc
  rw [hparse] at hpp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpp)
  refine pinlock_sound E rip L hL (fun c hc => hlong c (by rw [h20 c hc]; omega))
    (fun c hc => hkeylen.none_20 (h20 c hc)) w ⟨s1, ?_, x, alt, sep, ?_, hx⟩
  · rw [← prun_norm E rip hnumb]; exact hs1
  · rw [xrun_norm E hnumb, norm_flatMap_bytes] at hrun
    exact hrun

/-- **The script codes of a chain in the lock with pins.** -/
theorem pinlock_chain_codes (E : Env n Ty) (L : PinLock)
    (hno : ∀ g ∈ L.gates, g.first = false) {rs : List PRead} {sepEnd : ℕ}
    (hrun : PGatesRun E L.gatesOff 0 L.gates rs sepEnd) :
    (chainPlaces 0 rs).Pairwise (· < ·) ∧ (∀ p ∈ chainPlaces 0 rs, p ≤ L.bytes.length) ∧
      ((chainPlaces 0 rs).map fun p => L.bytes.drop p).Pairwise (· ≠ ·) := by
  refine chain_codes_of_run E L.bytes hno ?_ hrun
  have : L.bytes.length = L.gatesOff + ((pgatesProg L.gates).bytes.length +
      (opsProg ((tailOps Pad.none L.fresh).map XOp.base)).bytes.length) := by
    simp [PinLock.bytes, PinLock.rest, PinLock.gatesOff, Prog.bytes_append]
  omega

/-- **The same for a chain, with its places.** -/
theorem pin_bytes_chain (E : Env n Ty) (rip : Bytes → Bytes) (hnumb : NumberBytes E)
    (hlong : LongNumberContract E) (hkeylen : KeyLengthContract E) (L : PinLock) (b : Bytes)
    (hparse : pparse b = some (L.prefixOps.map POp.norm, L.rest.norm)) (hL : L.Valid)
    (h20 : ∀ c ∈ L.pool, c.length = 20) (hno : ∀ g ∈ L.gates, g.first = false) (w : List Bytes)
    (hacc : PinBytesAccept E rip b w) :
    ∃ idx tags ds rs last left sepEnd, w = pflat L.k 0 idx tags rs ++ [last] ∧
      idx.length = L.gates.length ∧ tags.length = L.k ∧
      List.Forall₂ (fun x d => E.numOf x = some d) idx ds ∧
      pinRun L.k 0 L.pool.reverse ds =
        some (rs.map fun r => E.hash160 r.H, tags.map rip, left) ∧
      ((rs.map fun r => E.hash160 r.H) ++ tags.map rip ++ left).Perm L.pool ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh ∧
      ((chainPlaces 0 rs).map fun p => b.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) := by
  obtain ⟨hb, idx, tags, ds, rs, last, left, sepEnd, hw, hidx, htags, hfor, hpr, hperm, hgates,
    hcheck⟩ := pin_bytes_sound E rip hnumb hlong hkeylen L b hparse hL h20 w hacc
  obtain ⟨-, -, hcodes⟩ := pinlock_chain_codes E L hno hgates
  rw [hb] at hcodes
  exact ⟨idx, tags, ds, rs, last, left, sepEnd, hw, hidx, htags, hfor, hpr, hperm, hgates, hcheck,
    hcodes, hgates.chain_at hno⟩

end Gate
