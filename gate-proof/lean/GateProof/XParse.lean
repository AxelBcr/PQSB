/-
From bytes to a script of the model.

`Prog.bytes` writes a script of `XScript.lean` out as bytes. This file goes the other way, so that
a script that is given as bytes can be checked against the model directly.

* `parse`: reads bytes as a script. It knows the opcodes of the model, `OP_IF` with and without
  `OP_ELSE`, and pushes in the one form in which the model writes them: the shortest. Anything
  else, a push that is cut off, or an `OP_IF` that is not closed, gives `none`.
* `parse_bytes`: what `parse` returns has the bytes that were given. So the parser cannot read a
  script as another script: whatever it reads, the model writes back as the same bytes.
* Two scripts of the model can have the same bytes: `Op.num 67` and a push of the byte `0x43` are
  both `01 43`. `Prog.norm` is the form that the parser returns: a number is `OP_1` to `OP_16`,
  or a push of its bytes. `norm_bytes`: it has the same bytes. `xrun_norm`: it runs the same, when
  a number that the script pushes is the bytes of that number (`hnum`).

So for a script `b` given as bytes and a lock `L` of the model: if `parse b = some L.prog.norm`,
which Lean decides by running the parser, then `b` is `L.bytes` (`parse_eq_norm_bytes`), and what
the theorems say about a run of `L.prog` holds for a run of the parsed script (`xrun_norm`).
`XEmitCheck.lean` makes that test for the scripts of `gate_lock.py`.

What this does not show: that Bitcoin Core reads these bytes as these opcodes. That is the table
in `singles` and `readOp`, 24 opcodes with the four of `parseSeq`, and the pushes, to be read against `script.h`, and the comparison of
verdicts with Bitcoin Core in `gate-proof/check/`.
-/
import GateProof.XScript

namespace Gate

deriving instance DecidableEq for Op
deriving instance DecidableEq for XOp
deriving instance DecidableEq for Prog

/-! ### One opcode -/

/-- The opcodes of one byte that the model has, but for `OP_IF`, `OP_ELSE`, `OP_ENDIF` and
`OP_CODESEPARATOR`, which `parseSeq` reads, and `OP_1` to `OP_16`. -/
def singles : List (UInt8 × XOp) :=
  [(0x76, .base .dup), (0x75, .base .drop), (0x6d, .base .twoDrop), (0x78, .base .over),
    (0x61, .base .nop), (0x79, .base .pick), (0x7a, .base .roll), (0xa3, .base .min),
    (0x82, .base .size), (0xa1, .base .lessThanOrEqual), (0x69, .base .verify),
    (0xa9, .base .hash160), (0x88, .base .equalVerify), (0xad, .base .checkSigVerify),
    (0xac, .base .checkSig), (0x7c, .swap), (0x71, .twoRot), (0x6b, .toAlt), (0x6c, .fromAlt),
    (0x74, .depth)]

def lookupOp : List (UInt8 × XOp) → UInt8 → Option XOp
  | [], _ => none
  | p :: l, b => if b = p.1 then some p.2 else lookupOp l b

theorem lookupOp_mem : ∀ (l : List (UInt8 × XOp)) (b : UInt8) (o : XOp),
    lookupOp l b = some o → (b, o) ∈ l
  | [], _, _, h => by simp [lookupOp] at h
  | p :: l, b, o, h => by
    simp only [lookupOp] at h
    split_ifs at h with hb
    · obtain rfl := Option.some.inj h
      subst hb
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupOp_mem l b o h)

theorem singles_bytes : ∀ p ∈ singles, p.2.bytes = [p.1] := by
  intro p hp
  simp only [singles, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- One opcode that is not `OP_IF`, `OP_ELSE`, `OP_ENDIF` or `OP_CODESEPARATOR`, from its first
byte and the bytes after it. Returns the opcode and the bytes that are left. A push is read in
its shortest form only: one length byte up to 75 bytes, `OP_PUSHDATA1` from 76 to 255, and
`OP_PUSHDATA2` from 256. -/
def readOp (b : UInt8) (rest : Bytes) : Option (XOp × Bytes) :=
  if b = 0x00 then some (.base (.push []), rest)
  else if b.toNat < 76 then
    if b.toNat ≤ rest.length then
      some (.base (.push (rest.take b.toNat)), rest.drop b.toNat)
    else none
  else if b = 0x4c then
    match rest with
    | l :: rest' =>
      if 76 ≤ l.toNat ∧ l.toNat ≤ rest'.length then
        some (.base (.push (rest'.take l.toNat)), rest'.drop l.toNat)
      else none
    | [] => none
  else if b = 0x4d then
    match rest with
    | lo :: hi :: rest' =>
      if 256 ≤ lo.toNat + 256 * hi.toNat ∧ lo.toNat + 256 * hi.toNat ≤ rest'.length then
        some (.base (.push (rest'.take (lo.toNat + 256 * hi.toNat))),
          rest'.drop (lo.toNat + 256 * hi.toNat))
      else none
    | _ => none
  else if 0x51 ≤ b.toNat ∧ b.toNat ≤ 0x60 then some (.base (.num (b.toNat - 0x50)), rest)
  else (lookupOp singles b).map fun o => (o, rest)

theorem ofNat_toNat_u8 (b : UInt8) : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat

/-- What `readOp` reads is what the model writes. -/
theorem readOp_bytes {b : UInt8} {rest : Bytes} {o : XOp} {rest' : Bytes}
    (h : readOp b rest = some (o, rest')) : b :: rest = o.bytes ++ rest' := by
  unfold readOp at h
  by_cases h0 : b = 0x00
  · rw [if_pos h0] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst h0
    rfl
  rw [if_neg h0] at h
  by_cases h1 : b.toNat < 76
  · rw [if_pos h1] at h
    split_ifs at h with h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have hl : (rest.take b.toNat).length = b.toNat := by simp [h2]
    simp only [XOp.bytes, Op.bytes, pushData, hl, h1, if_true, ofNat_toNat_u8, List.cons_append,
      List.take_append_drop]
  rw [if_neg h1] at h
  by_cases h3 : b = 0x4c
  · rw [if_pos h3] at h
    subst h3
    match rest, h with
    | [], h => exact absurd h (by simp)
    | l :: r, h =>
      dsimp only at h
      split_ifs at h with hl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hlen : (r.take l.toNat).length = l.toNat := by simp [hl.2]
      have h76 : ¬ l.toNat < 76 := by omega
      have h256 : l.toNat < 256 := Nat.lt_of_lt_of_le l.toNat_lt (by norm_num)
      simp only [XOp.bytes, Op.bytes, pushData, hlen, h76, if_false, h256, if_true,
        ofNat_toNat_u8, List.cons_append, List.take_append_drop]
  rw [if_neg h3] at h
  by_cases h4 : b = 0x4d
  · rw [if_pos h4] at h
    subst h4
    match rest, h with
    | [], h => exact absurd h (by simp)
    | [_], h => exact absurd h (by simp)
    | lo :: hi :: r, h =>
      dsimp only at h
      split_ifs at h with hl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hlen : (r.take (lo.toNat + 256 * hi.toNat)).length = lo.toNat + 256 * hi.toNat := by
        simp [hl.2]
      have h76 : ¬ lo.toNat + 256 * hi.toNat < 76 := by omega
      have h256 : ¬ lo.toNat + 256 * hi.toNat < 256 := by omega
      have hlo : lo.toNat < 256 := Nat.lt_of_lt_of_le lo.toNat_lt (by norm_num)
      have hmod : (lo.toNat + 256 * hi.toNat) % 256 = lo.toNat := by omega
      have hdiv : (lo.toNat + 256 * hi.toNat) / 256 = hi.toNat := by omega
      simp only [XOp.bytes, Op.bytes, pushData, hlen, h76, if_false, h256, hmod, hdiv,
        ofNat_toNat_u8, List.cons_append, List.take_append_drop]
  rw [if_neg h4] at h
  by_cases h5 : 0x51 ≤ b.toNat ∧ b.toNat ≤ 0x60
  · rw [if_pos h5] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have hk0 : b.toNat - 0x50 ≠ 0 := by omega
    have hk16 : b.toNat - 0x50 ≤ 16 := by omega
    have hsum : 0x50 + (b.toNat - 0x50) = b.toNat := by omega
    simp only [XOp.bytes, Op.bytes, pushNum, hk0, if_false, hk16, if_true, hsum, ofNat_toNat_u8,
      List.cons_append, List.nil_append]
  rw [if_neg h5] at h
  obtain ⟨o', ho', hpair⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have := singles_bytes _ (lookupOp_mem _ _ _ ho')
  simp only at this
  rw [this]
  rfl

/-! ### A script -/

/-- Reads instructions until the bytes end or an `OP_ELSE` or `OP_ENDIF` of this level stands in
front. Returns the script that was read and the bytes from there on. `fuel` bounds the depth of
the recursion: one more than the number of bytes is enough. -/
def parseSeq : ℕ → Bytes → Option (Prog × Bytes)
  | 0, _ => none
  | _ + 1, [] => some (.done, [])
  | fuel + 1, b :: rest =>
    if b = 0x67 ∨ b = 0x68 then some (.done, b :: rest)
    else if b = 0x63 then
      match parseSeq fuel rest with
      | some (t, c :: r1) =>
        if c = 0x67 then
          match parseSeq fuel r1 with
          | some (e, c2 :: r2) =>
            if c2 = 0x68 then (parseSeq fuel r2).map fun x => (.ite t e x.1, x.2) else none
          | _ => none
        else if c = 0x68 then (parseSeq fuel r1).map fun x => (.when t x.1, x.2)
        else none
      | _ => none
    else if b = 0xab then (parseSeq fuel rest).map fun x => (.sep x.1, x.2)
    else
      match readOp b rest with
      | some (o, rest') => (parseSeq fuel rest').map fun x => (.op o x.1, x.2)
      | none => none

/-- **A script from its bytes.** -/
def parse (b : Bytes) : Option Prog :=
  match parseSeq (b.length + 1) b with
  | some (P, []) => some P
  | _ => none

theorem parseSeq_bytes : ∀ (fuel : ℕ) (b : Bytes) (P : Prog) (left : Bytes),
    parseSeq fuel b = some (P, left) → b = P.bytes ++ left
  | 0, _, _, _, h => by simp [parseSeq] at h
  | fuel + 1, [], P, left, h => by
    simp only [parseSeq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | fuel + 1, b :: rest, P, left, h => by
    simp only [parseSeq] at h
    split_ifs at h with h1 h2 h3
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · subst h2
      split at h
      · rename_i t c r1 ht
        have e1 := parseSeq_bytes fuel rest t (c :: r1) ht
        split_ifs at h with hc hc'
        · subst hc
          split at h
          · rename_i e c2 r2 he
            have e2 := parseSeq_bytes fuel r1 e (c2 :: r2) he
            split_ifs at h with hc2
            subst hc2
            obtain ⟨x, hx, hx'⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx'
            have e3 := parseSeq_bytes fuel r2 x.1 x.2 hx
            rw [e1, e2, e3]
            simp [Prog.bytes]
          · exact absurd h (by simp)
        · subst hc'
          obtain ⟨x, hx, hx'⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx'
          have e3 := parseSeq_bytes fuel r1 x.1 x.2 hx
          rw [e1, e3]
          simp [Prog.bytes]
      · exact absurd h (by simp)
    · subst h3
      obtain ⟨x, hx, hx'⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx'
      have e3 := parseSeq_bytes fuel rest x.1 x.2 hx
      rw [e3]
      simp [Prog.bytes]
    · split at h
      · rename_i o rest' ho
        obtain ⟨x, hx, hx'⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx'
        have e3 := parseSeq_bytes fuel rest' x.1 x.2 hx
        rw [readOp_bytes ho, e3]
        simp [Prog.bytes]
      · exact absurd h (by simp)

/-- **What the parser reads, the model writes back as the same bytes.** -/
theorem parse_bytes {b : Bytes} {P : Prog} (h : parse b = some P) : P.bytes = b := by
  unfold parse at h
  split at h
  · rename_i P' hP
    obtain rfl := Option.some.inj h
    have := parseSeq_bytes _ b _ _ hP
    simpa using this.symm
  · exact absurd h (by simp)

/-! ### The form that the parser returns -/

/-- A number is `OP_1` to `OP_16`, or a push of its bytes. -/
def XOp.norm : XOp → XOp
  | .base (.num k) => if 1 ≤ k ∧ k ≤ 16 then .base (.num k) else .base (.push (numBytes k))
  | o => o

def Prog.norm : Prog → Prog
  | .done => .done
  | .op o r => .op o.norm r.norm
  | .sep r => .sep r.norm
  | .ite t e r => .ite t.norm e.norm r.norm
  | .when t r => .when t.norm r.norm

theorem XOp.norm_bytes (o : XOp) : o.norm.bytes = o.bytes := by
  cases o with
  | base o =>
    cases o with
    | num k =>
      simp only [XOp.norm]
      split_ifs with h
      · rfl
      · simp only [XOp.bytes, Op.bytes, pushNum]
        by_cases h0 : k = 0
        · subst h0; rfl
        · have : ¬ k ≤ 16 := by omega
          simp [h0, this]
    | _ => rfl
  | _ => rfl

theorem Prog.norm_bytes (P : Prog) : P.norm.bytes = P.bytes := by
  induction P with
  | done => rfl
  | op o r ih => simp [Prog.norm, Prog.bytes, XOp.norm_bytes, ih]
  | sep r ih => simp [Prog.norm, Prog.bytes, ih]
  | ite t e r iht ihe ihr => simp [Prog.norm, Prog.bytes, iht, ihe, ihr]
  | when t r iht ihr => simp [Prog.norm, Prog.bytes, iht, ihr]

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-- An opcode and its form run the same, when a number that the script pushes is the bytes of
that number. -/
theorem xstep_norm (E : Env n Ty) (hnum : ∀ k, E.ofNum k = numBytes k) (o : XOp) (st : XState) :
    xstep E o.norm st = xstep E o st := by
  cases o with
  | base o =>
    cases o with
    | num k =>
      simp only [XOp.norm]
      split_ifs with h
      · rfl
      · simp [xstep, stepOp, hnum]
    | _ => rfl
  | _ => rfl

/-- **A script and its form run the same,** from every state and at every place. -/
theorem xrun_norm (E : Env n Ty) (hnum : ∀ k, E.ofNum k = numBytes k) (P : Prog) :
    ∀ (off : ℕ) (st : XState), xrun E P.norm off st = xrun E P off st := by
  induction P with
  | done => intro off st; rfl
  | op o r ih =>
    intro off st
    simp only [Prog.norm, xrun, xstep_norm E hnum, XOp.norm_bytes]
    cases xstep E o st with
    | none => rfl
    | some st' => simp [ih]
  | sep r ih => intro off st; simp only [Prog.norm, xrun, ih]
  | ite t e r iht ihe ihr =>
    intro off st
    simp only [Prog.norm, xrun, Prog.norm_bytes]
    cases st.stack with
    | nil => rfl
    | cons c s =>
      simp only [iht, ihe]
      congr 1
      funext st1
      exact ihr _ st1
  | when t r iht ihr =>
    intro off st
    simp only [Prog.norm, xrun, Prog.norm_bytes]
    cases st.stack with
    | nil => rfl
    | cons c s =>
      simp only [iht]
      congr 1
      funext st1
      exact ihr _ st1

/-- **A script given as bytes is the model's.** If the parser reads `b` as the form of a script
`P` of the model, `b` is the bytes of `P`. -/
theorem parse_eq_norm_bytes {b : Bytes} {P : Prog} (h : parse b = some P.norm) : P.bytes = b := by
  rw [← Prog.norm_bytes]
  exact parse_bytes h

end Gate
