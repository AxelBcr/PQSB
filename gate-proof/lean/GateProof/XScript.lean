/-
A script with branches, separators inside them, and the alt stack.

`Script.lean` and `Emit.lean` give `OP_IF` a meaning only where a table chooses a bank, by a
function on a tree. The gate lock of `gate-private-choices.md` puts `OP_CODESEPARATOR` inside the
branches of an `OP_IF`, and hands limits to its gates over the alt stack. This file is a model for
that.

* `Prog`: a script as a tree. An instruction is an opcode, a separator, or
  `OP_IF <then> OP_ELSE <else> OP_ENDIF` with two scripts inside.
* `Prog.bytes`: the bytes of a script.
* `xrun`: the run of a script that starts at a given byte of the whole script. `OP_IF` takes the
  top item and runs one branch. A separator that runs sets the place where the script code
  starts to the byte after it. A separator in the branch that is not taken does nothing, because
  that branch does not run. So the script code of a check starts after the last separator that
  ran, and where that is follows from the bytes in front of it.
* `Tree`: nested `OP_IF` with a run of opcodes at each leaf, and `tree_run`: a run that gets
  through a tree took items from the stack for the branch points on one path, and ran one leaf.

The opcodes are those of `Script.lean` and five more: `OP_SWAP`, `OP_2ROT`, `OP_TOALTSTACK`,
`OP_FROMALTSTACK`, `OP_DEPTH`. An `OP_IF` can also stand without an `OP_ELSE` (`Prog.when`): a
false item then runs nothing.
-/
import GateProof.Fold

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### The machine -/

/-- The opcodes of `Script.lean`, and four more. -/
inductive XOp
  | base (o : Op)
  | swap | twoRot | toAlt | fromAlt | depth

def XOp.bytes : XOp → Bytes
  | .base o => o.bytes
  | .swap => [0x7c] | .twoRot => [0x71] | .toAlt => [0x6b] | .fromAlt => [0x6c]
  | .depth => [0x74]

/-- The stack, the alt stack, and where the script code starts. -/
structure XState where
  stack : List Bytes
  alt : List Bytes
  sep : ℕ

/-- One opcode. `OP_2ROT` moves the fifth and sixth items to the top. -/
noncomputable def xstep (E : Env n Ty) : XOp → XState → Option XState
  | .base o, st => (stepOp E o ⟨st.stack, st.sep⟩).map fun s => ⟨s.stack, st.alt, s.sep⟩
  | .swap, ⟨a :: b :: s, alt, sep⟩ => some ⟨b :: a :: s, alt, sep⟩
  | .twoRot, ⟨a :: b :: c :: d :: e :: f :: s, alt, sep⟩ =>
      some ⟨e :: f :: a :: b :: c :: d :: s, alt, sep⟩
  | .toAlt, ⟨a :: s, alt, sep⟩ => some ⟨s, a :: alt, sep⟩
  | .fromAlt, ⟨s, a :: alt, sep⟩ => some ⟨a :: s, alt, sep⟩
  | .depth, ⟨s, alt, sep⟩ => if s.length < 2 ^ 31 then some ⟨E.ofNum s.length :: s, alt, sep⟩ else none
  | _, _ => none

/-- A run of opcodes with no branch and no separator. -/
noncomputable def xrunOps (E : Env n Ty) : List XOp → XState → Option XState
  | [], st => some st
  | o :: os, st => (xstep E o st).bind (xrunOps E os)

theorem xrunOps_append (E : Env n Ty) (a b : List XOp) (st : XState) :
    xrunOps E (a ++ b) st = (xrunOps E a st).bind (xrunOps E b) := by
  induction a generalizing st with
  | nil => rfl
  | cons o os ih =>
    simp only [List.cons_append, xrunOps]
    cases xstep E o st with
    | none => rfl
    | some st' => simpa using ih st'

/-- Opcodes of `Script.lean` run as there, and leave the alt stack alone. -/
theorem xrunOps_base (E : Env n Ty) (ops : List Op) (st : XState) :
    xrunOps E (ops.map XOp.base) st =
      (run E ops ⟨st.stack, st.sep⟩).map fun s => ⟨s.stack, st.alt, s.sep⟩ := by
  induction ops generalizing st with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, xrunOps, xstep, run]
    cases stepOp E o ⟨st.stack, st.sep⟩ with
    | none => rfl
    | some s => simpa using ih ⟨s.stack, st.alt, s.sep⟩

/-! ### Scripts with branches -/

/-- A script: nothing, or an opcode, a separator or an `OP_IF` with its two branches, followed by
the rest. -/
inductive Prog
  | done
  | op (o : XOp) (rest : Prog)
  | sep (rest : Prog)
  | ite (thn els : Prog) (rest : Prog)
  | when (thn : Prog) (rest : Prog)

/-- The bytes of a script. `when` is `OP_IF <then> OP_ENDIF`, with no `OP_ELSE`. -/
def Prog.bytes : Prog → Bytes
  | .done => []
  | .op o r => o.bytes ++ r.bytes
  | .sep r => 0xab :: r.bytes
  | .ite t e r => 0x63 :: (t.bytes ++ 0x67 :: (e.bytes ++ 0x68 :: r.bytes))
  | .when t r => 0x63 :: (t.bytes ++ 0x68 :: r.bytes)

/-- One script after another. -/
def Prog.append : Prog → Prog → Prog
  | .done, q => q
  | .op o r, q => .op o (r.append q)
  | .sep r, q => .sep (r.append q)
  | .ite t e r, q => .ite t e (r.append q)
  | .when t r, q => .when t (r.append q)

instance : Append Prog := ⟨Prog.append⟩

theorem Prog.append_def (p q : Prog) : p ++ q = p.append q := rfl

theorem Prog.bytes_append (p q : Prog) : (p ++ q).bytes = p.bytes ++ q.bytes := by
  rw [Prog.append_def]
  induction p with
  | done => rfl
  | op o r ih => simp [Prog.append, Prog.bytes, ih]
  | sep r ih => simp [Prog.append, Prog.bytes, ih]
  | ite t e r _ _ ih => simp [Prog.append, Prog.bytes, ih]
  | when t r _ ih => simp [Prog.append, Prog.bytes, ih]

/-- **The run of a script whose first byte is byte `off` of the whole script.** `OP_IF` takes the
top item and runs the first branch when it is true and the second otherwise. A separator sets the
start of the script code to the byte after it. -/
noncomputable def xrun (E : Env n Ty) : Prog → ℕ → XState → Option XState
  | .done, _, st => some st
  | .op o r, off, st => (xstep E o st).bind (xrun E r (off + o.bytes.length))
  | .sep r, off, st => xrun E r (off + 1) ⟨st.stack, st.alt, off + 1⟩
  | .ite t e r, off, st =>
    match st.stack with
    | [] => none
    | c :: s =>
      (if E.truthy c then xrun E t (off + 1) ⟨s, st.alt, st.sep⟩
        else xrun E e (off + 1 + t.bytes.length + 1) ⟨s, st.alt, st.sep⟩).bind
        (xrun E r (off + 1 + t.bytes.length + 1 + e.bytes.length + 1))
  | .when t r, off, st =>
    match st.stack with
    | [] => none
    | c :: s =>
      (if E.truthy c then xrun E t (off + 1) ⟨s, st.alt, st.sep⟩
        else some ⟨s, st.alt, st.sep⟩).bind (xrun E r (off + 1 + t.bytes.length + 1))

theorem xrun_append (E : Env n Ty) (p q : Prog) (off : ℕ) (st : XState) :
    xrun E (p ++ q) off st = (xrun E p off st).bind (xrun E q (off + p.bytes.length)) := by
  rw [Prog.append_def]
  induction p generalizing off st with
  | done => simp [Prog.append, xrun, Prog.bytes]
  | op o r ih =>
    simp only [Prog.append, xrun, Prog.bytes, List.length_append]
    cases xstep E o st with
    | none => rfl
    | some st' =>
      simp only [Option.bind_some]
      rw [ih, Nat.add_assoc]
  | sep r ih =>
    simp only [Prog.append, xrun, Prog.bytes, List.length_cons]
    rw [ih]
    congr 2
    omega
  | ite t e r _ _ ih =>
    simp only [Prog.append, xrun, Prog.bytes, List.length_cons, List.length_append]
    cases st.stack with
    | nil => rfl
    | cons c s =>
      simp only
      rw [Option.bind_assoc]
      congr 1
      funext st1
      rw [ih]
      congr 2
      omega
  | when t r _ ih =>
    simp only [Prog.append, xrun, Prog.bytes, List.length_cons, List.length_append]
    cases st.stack with
    | nil => rfl
    | cons c s =>
      simp only
      rw [Option.bind_assoc]
      congr 1
      funext st1
      rw [ih]
      congr 2
      omega

/-- A run of opcodes as a script. -/
def opsProg : List XOp → Prog
  | [] => .done
  | o :: os => .op o (opsProg os)

def opsLen (ops : List XOp) : ℕ := (ops.flatMap XOp.bytes).length

theorem opsProg_bytes (ops : List XOp) : (opsProg ops).bytes = ops.flatMap XOp.bytes := by
  induction ops with
  | nil => rfl
  | cons o os ih => simp [opsProg, Prog.bytes, ih]

theorem xrun_opsProg (E : Env n Ty) (ops : List XOp) (off : ℕ) (st : XState) :
    xrun E (opsProg ops) off st = xrunOps E ops st := by
  induction ops generalizing off st with
  | nil => rfl
  | cons o os ih =>
    simp only [opsProg, xrun, xrunOps]
    cases xstep E o st with
    | none => rfl
    | some st' => simpa using ih _ st'

/-! ### Nested `OP_IF` -/

/-- Nested `OP_IF`: at a leaf, something that stands for a run of opcodes. -/
inductive Tree (α : Type)
  | leaf (a : α)
  | node (hi lo : Tree α)

variable {α : Type}

/-- The script of a tree: `OP_IF <hi> OP_ELSE <lo> OP_ENDIF`, and at a leaf its code. -/
def Tree.prog (code : α → Prog) : Tree α → Prog
  | .leaf a => code a
  | .node hi lo => .ite (hi.prog code) (lo.prog code) .done

/-- The leaves of a tree that starts at byte `off`, each with the byte at which its code starts. -/
def Tree.leaves (code : α → Prog) : Tree α → ℕ → List (ℕ × α)
  | .leaf a, off => [(off, a)]
  | .node hi lo, off =>
    hi.leaves code (off + 1) ++ lo.leaves code (off + 1 + (hi.prog code).bytes.length + 1)

/-- What stands at the leaves. -/
def Tree.items : Tree α → List α
  | .leaf a => [a]
  | .node hi lo => hi.items ++ lo.items

theorem Tree.leaves_items (code : α → Prog) (t : Tree α) (off : ℕ) :
    (t.leaves code off).map Prod.snd = t.items := by
  induction t generalizing off with
  | leaf a => rfl
  | node hi lo ih1 ih2 => simp [Tree.leaves, Tree.items, ih1, ih2]

/-- **A run through a tree.** If the script of a tree runs to the end, the stack was some items
for the branch points, then a rest, and the code of one leaf ran on that rest, from the byte at
which that leaf stands. The alt stack and the start of the script code reach the leaf
unchanged. -/
theorem tree_run (E : Env n Ty) (code : α → Prog) :
    ∀ (t : Tree α) (off : ℕ) (st st' : XState), xrun E (t.prog code) off st = some st' →
      ∃ p ∈ t.leaves code off, ∃ sels rest, st.stack = sels ++ rest ∧
        xrun E (code p.2) p.1 ⟨rest, st.alt, st.sep⟩ = some st'
  | .leaf a, off, st, st', h => ⟨(off, a), by simp [Tree.leaves], [], st.stack, rfl, h⟩
  | .node hi lo, off, st, st', h => by
    simp only [Tree.prog, xrun] at h
    cases hs : st.stack with
    | nil => rw [hs] at h; exact absurd h (by simp)
    | cons c s =>
      rw [hs] at h
      dsimp only at h
      obtain ⟨v, hv, hv'⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl : v = st' := by simpa [xrun] using hv'
      by_cases hc : E.truthy c
      · rw [if_pos hc] at hv
        obtain ⟨p, hp, sels, rest, hstack, hrun⟩ := tree_run E code hi (off + 1) _ v hv
        exact ⟨p, by simp [Tree.leaves, hp], c :: sels, rest, by simp at hstack; simp [hstack],
          hrun⟩
      · rw [if_neg hc] at hv
        obtain ⟨p, hp, sels, rest, hstack, hrun⟩ := tree_run E code lo _ _ v hv
        exact ⟨p, by simp [Tree.leaves, hp], c :: sels, rest, by simp at hstack; simp [hstack],
          hrun⟩

end Gate
