/-
The lock with tags over groups given as bytes, as `PinsBytes.lean` gives the lock with pins.

`tparse` reads the picks as a list of `IOp` up to the first `OP_OVER` (0x78), with which the first
gate starts and which the picks do not use, and hands the rest to `parse`: `OP_ADD` (0x93),
`OP_SUB` (0x94), `OP_ABS` (0x90), `OP_2DUP` (0x6e), `OP_3DUP` (0x6f) and `OP_RIPEMD160` (0xa6), or an
opcode of the model that is no branch.

* `tparse_bytes`: what `tparse` returns has the bytes that were given.
* `irun_norm`: the picks in the form that the parser returns run as the picks of the model, when a
  number that the script pushes is the bytes of that number (`NumberBytes`).
* `tag_bytes_sound`, `tag_bytes_chain`: a lock given as bytes that `tparse` reads as its script.
  Every witness that the bytes accept is as `tlock_sound` says; the `h + 1` script codes are pairwise
  different and gate `i` takes the places `i` and `i + 1`.
-/
import GateProof.TagFirst

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### The parser of the picks -/

def readIOp (b : UInt8) (rest : Bytes) : Option (IOp × Bytes) :=
  if b = 0x93 then some (.add, rest)
  else if b = 0x94 then some (.sub, rest)
  else if b = 0x90 then some (.abs, rest)
  else if b = 0x6e then some (.twoDup, rest)
  else if b = 0x6f then some (.threeDup, rest)
  else if b = 0xa6 then some (.ripemd160, rest)
  else
    match readOp b rest with
    | some (.base o, r) => some (.base o, r)
    | _ => none

theorem readIOp_bytes {b : UInt8} {rest : Bytes} {o : IOp} {r : Bytes}
    (h : readIOp b rest = some (o, r)) : b :: rest = o.bytes ++ r := by
  unfold readIOp at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;>
    first
    | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); subst_vars; rfl)
    | skip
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
def tparseSeq : ℕ → Bytes → Option (List IOp × Bytes)
  | 0, _ => none
  | _ + 1, [] => some ([], [])
  | fuel + 1, b :: rest =>
    if b = 0x78 then some ([], b :: rest)
    else
      match readIOp b rest with
      | some (o, r) => (tparseSeq fuel r).map fun x => (o :: x.1, x.2)
      | none => none

/-- **A lock with tags over groups from its bytes:** the picks, then the rest as `parse` reads it. -/
def tparse (b : Bytes) : Option (List IOp × Prog) :=
  match tparseSeq (b.length + 1) b with
  | some (pre, rest) => (parse rest).map fun P => (pre, P)
  | none => none

theorem tparseSeq_bytes : ∀ (fuel : ℕ) (b : Bytes) (pre : List IOp) (rest : Bytes),
    tparseSeq fuel b = some (pre, rest) → b = pre.flatMap IOp.bytes ++ rest
  | 0, _, _, _, h => by simp [tparseSeq] at h
  | _ + 1, [], pre, rest, h => by
    simp only [tparseSeq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | fuel + 1, b :: r, pre, rest, h => by
    simp only [tparseSeq] at h
    split_ifs at h with h78
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · cases hr : readIOp b r with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some p =>
        obtain ⟨o, r'⟩ := p
        rw [hr] at h
        obtain ⟨⟨pre', rest'⟩, hs, hx⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        rw [readIOp_bytes hr, tparseSeq_bytes fuel r' pre' _ hs]
        simp

/-- **What `tparse` reads is what the model writes.** -/
theorem tparse_bytes {b : Bytes} {pre : List IOp} {P : Prog} (h : tparse b = some (pre, P)) :
    pre.flatMap IOp.bytes ++ P.bytes = b := by
  unfold tparse at h
  cases hs : tparseSeq (b.length + 1) b with
  | none => rw [hs] at h; exact absurd h (by simp)
  | some p =>
    obtain ⟨pre', rest⟩ := p
    rw [hs] at h
    obtain ⟨P', hP, hx⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    rw [parse_bytes hP]
    exact (tparseSeq_bytes _ b pre' rest hs).symm

/-! ### The form that the parser returns -/

/-- A number is `OP_1` to `OP_16`, or a push of its bytes, as `POp.norm`. -/
def IOp.norm : IOp → IOp
  | .base (.num k) => if 1 ≤ k ∧ k ≤ 16 then .base (.num k) else .base (.push (numBytes k))
  | o => o

theorem IOp.norm_bytes (o : IOp) : o.norm.bytes = o.bytes := by
  cases o with
  | base o =>
    have h := POp.norm_bytes (.base o)
    cases o with
    | num k =>
      simp only [POp.norm, IOp.norm, POp.bytes, IOp.bytes] at h ⊢
      split_ifs at h ⊢ <;> simp_all
    | _ => rfl
  | _ => rfl

theorem istep_norm (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes) (hnum : NumberBytes E)
    (o : IOp) (st : State) : istep E A rip o.norm st = istep E A rip o st := by
  cases o with
  | base o =>
    cases o with
    | num k =>
      simp only [IOp.norm]
      split_ifs
      · rfl
      · simp [istep, stepOp, hnum k]
    | _ => rfl
  | _ => rfl

theorem irun_norm (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes) (hnum : NumberBytes E)
    (ops : List IOp) (st : State) : irun E A rip (ops.map IOp.norm) st = irun E A rip ops st := by
  induction ops generalizing st with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, irun, istep_norm E A rip hnum]
    cases istep E A rip o st with
    | none => rfl
    | some st' => simpa using ih st'

theorem inorm_flatMap_bytes (ops : List IOp) :
    (ops.map IOp.norm).flatMap IOp.bytes = ops.flatMap IOp.bytes := by
  induction ops with
  | nil => rfl
  | cons o os ih => simp [IOp.norm_bytes, ih]

/-! ### The lock given as bytes -/

/-- The script read by `tparse` from the bytes `b` accepts the witness `w`. -/
def TagBytesAccept (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes) (b : Bytes) (w : List Bytes) :
    Prop :=
  ∃ pre P, tparse b = some (pre, P) ∧ ∃ s1, irun E A rip pre ⟨w, 0⟩ = some s1 ∧
    ∃ x alt sep, xrun E P (pre.flatMap IOp.bytes).length ⟨s1.stack, [], s1.sep⟩ =
      some ⟨[x], alt, sep⟩ ∧ E.truthy x = true

/-- **The lock with tags over groups, given as bytes.** `tparse` reads the bytes `b` as the script
of `L`. Then `b` is that script, and every witness that the script read from `b` accepts is as
`tlock_sound` says. -/
theorem tag_bytes_sound (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes) (hnumb : NumberBytes E)
    (hA : IntContract E A) (hD : DigestLengthContract E rip) (hkeylen : KeyLengthContract E)
    (L : TLock) (b : Bytes) (hparse : tparse b = some (L.prefixOps.map IOp.norm, L.rest.norm))
    (hL : L.ok = true) (h20 : ∀ c ∈ L.pool, c.length = 20) (hnd : L.pool.Nodup) (w : List Bytes)
    (hacc : TagBytesAccept E A rip b w) :
    L.bytes = b ∧ ∃ (v : TLabel → Bytes) (last : Bytes) (S : TW) (rs : List PRead) (sepEnd : ℕ),
      w = (below0 L.ngroups L.gates.length).reverse.map v ++ [last] ∧
      twalkRun (fun p => E.hash160 (v (.gH p))) (fun g => rip (v (.tag g))) L.G0
        ⟨L.pool.reverse, fun _ => 0, [], []⟩ L.evs = some S ∧
      twalkJoins S = true ∧
      flat rs = (belowEnd L.gates.length).reverse.map v ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh := by
  have hb : L.bytes = b := by
    have := tparse_bytes hparse
    rw [inorm_flatMap_bytes, Prog.norm_bytes] at this
    exact this
  refine ⟨hb, ?_⟩
  obtain ⟨pre, P, hpp, s1, hs1, x, alt, sep, hrun, hx⟩ := hacc
  rw [hparse] at hpp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpp)
  refine tlock_sound E A rip hA hD L hL h20 (fun c hc => hkeylen.none_20 (h20 c hc)) hnd w
    ⟨s1, ?_, x, alt, sep, ?_, hx⟩
  · rw [← irun_norm E A rip hnumb]; exact hs1
  · rw [xrun_norm E hnumb, inorm_flatMap_bytes] at hrun
    exact hrun

/-- **The script codes of the chain in the lock with tags over groups.** -/
theorem tlock_chain_codes (E : Env n Ty) (L : TLock)
    (hno : ∀ g ∈ L.gates, g.first = false) {rs : List PRead} {sepEnd : ℕ}
    (hrun : PGatesRun E L.gatesOff 0 L.gates rs sepEnd) :
    (chainPlaces 0 rs).Pairwise (· < ·) ∧ (∀ p ∈ chainPlaces 0 rs, p ≤ L.bytes.length) ∧
      ((chainPlaces 0 rs).map fun p => L.bytes.drop p).Pairwise (· ≠ ·) := by
  refine chain_codes_of_run E L.bytes hno ?_ hrun
  have : L.bytes.length = L.gatesOff + ((pgatesProg L.gates).bytes.length +
      (opsProg ((tailOps Pad.none L.fresh).map XOp.base)).bytes.length) := by
    simp [TLock.bytes, TLock.rest, TLock.gatesOff, Prog.bytes_append]
  omega

/-- **The same for a chain, with its places.** -/
theorem tag_bytes_chain (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes) (hnumb : NumberBytes E)
    (hA : IntContract E A) (hD : DigestLengthContract E rip) (hkeylen : KeyLengthContract E)
    (L : TLock) (b : Bytes) (hparse : tparse b = some (L.prefixOps.map IOp.norm, L.rest.norm))
    (hL : L.ok = true) (h20 : ∀ c ∈ L.pool, c.length = 20) (hnd : L.pool.Nodup)
    (hno : ∀ g ∈ L.gates, g.first = false) (w : List Bytes) (hacc : TagBytesAccept E A rip b w) :
    ∃ (v : TLabel → Bytes) (last : Bytes) (S : TW) (rs : List PRead) (sepEnd : ℕ),
      w = (below0 L.ngroups L.gates.length).reverse.map v ++ [last] ∧
      twalkRun (fun p => E.hash160 (v (.gH p))) (fun g => rip (v (.tag g))) L.G0
        ⟨L.pool.reverse, fun _ => 0, [], []⟩ L.evs = some S ∧
      twalkJoins S = true ∧
      flat rs = (belowEnd L.gates.length).reverse.map v ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh ∧
      ((chainPlaces 0 rs).map fun p => b.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) := by
  obtain ⟨hb, v, last, S, rs, sepEnd, hw, hwalk, hj, hfl, hgates, hcheck⟩ :=
    tag_bytes_sound E A rip hnumb hA hD hkeylen L b hparse hL h20 hnd w hacc
  obtain ⟨-, -, hcodes⟩ := tlock_chain_codes E L hno hgates
  rw [hb] at hcodes
  exact ⟨v, last, S, rs, sepEnd, hw, hwalk, hj, hfl, hgates, hcheck, hcodes, hgates.chain_at hno⟩

end Gate
