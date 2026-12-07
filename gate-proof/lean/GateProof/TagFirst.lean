/-
The candidate with tags over groups, checked first, interleaved (`research/tagfirst/` on the branch
`pqai-btc-tagfirst`, `ilock.py`): the model, the program, and the run of its picks one step at a time.

A schedule is a list of events. `grp g` checks the tag of group `g`: the indexes of the group's
lookups are fetched with `OP_ROLL`, joined into a number (`|w0 - w1|`, `w0 + w1 - w2` or
`w0 - w1 + w2`), and that number picks the tag's commitment out of the pool, which is tested with
`OP_RIPEMD160`. `look` is a lookup whose index is a copy on top, left there by its group's tag check.
`free` is a lookup with an index of its own.

**The model.** The model of `Script.lean` reads numbers as naturals (`Env.numOf`), and its picks
need nothing more. The joins need signed numbers: `OP_SUB` may give a negative number that `OP_ADD`
then brings back. They are added in a layer of their own, as `POp` was in `Pins.lean`, and `Op`,
`Env`, `parse` and `POp` are left as they are:

* `IArith`: a signed reading of a stack item and the item of a signed number, given beside `Env`;
* `IntContract` (contract 7): `Env.numOf` is the signed reading where it is not negative; an item of
  more than four bytes is no number; a number read has absolute value below `2^31`; and the item of a
  signed number reads back as that number when it is below `2^31` in absolute value, and as no number
  otherwise (Bitcoin's `CScriptNum` with its limit of four bytes);
* `DigestLengthContract` (contract 8): `OP_HASH160` and `OP_RIPEMD160` push 20 bytes;
* `IOp`: an opcode of the model, `OP_RIPEMD160`, `OP_ADD`, `OP_SUB`, `OP_ABS`, `OP_2DUP` or `OP_3DUP`;
  `istep` runs it. `OP_ADD` here is signed, unlike `POp.add`.

**The program.** `TStep` is one block of the picks: a fetch `<d> OP_ROLL`, a join, the variable
`OP_ROLL`, a tag's check `<d> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY`, an opening's check
`<d> OP_PICK OP_HASH160 OP_EQUALVERIFY`. `genEvs` writes the blocks for a list of events as
`ilock.script_of` does, keeping the same count: the copies above the pool (`top`), the commitments
the script counts as left (`pool`), and the witness items under the pool by name (`below`, bottom
first). A fixed depth is `top + pool + ` the place of its item in `below`, counted from the top.
-/
import GateProof.PinsBytes
import GateProof.PinsCount

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### Signed numbers, and two more contracts -/

/-- A signed reading of a stack item, and the item of a signed number, beside `Env`. -/
structure IArith where
  intOf : Bytes → Option ℤ
  ofInt : ℤ → Bytes

/-- **Contract 7, `IntContract`.** Bitcoin's numbers, with its limit of four bytes: `numOf` is the
signed reading where it is not negative; an item of more than four bytes is no number; a number read
is below `2^31` in absolute value; the item of `z` reads back as `z` when `|z| < 2^31`, and as no
number otherwise. -/
def IntContract (E : Env n Ty) (A : IArith) : Prop :=
  (∀ b, E.numOf b = (A.intOf b).bind fun z => if 0 ≤ z then some z.toNat else none) ∧
  (∀ b, 4 < b.length → A.intOf b = none) ∧
  (∀ b z, A.intOf b = some z → |z| < 2 ^ 31) ∧
  (∀ z : ℤ, A.intOf (A.ofInt z) = if |z| < 2 ^ 31 then some z else none)

/-- **Contract 8, `DigestLengthContract`.** `OP_HASH160` and `OP_RIPEMD160` push 20 bytes. -/
def DigestLengthContract (E : Env n Ty) (rip : Bytes → Bytes) : Prop :=
  (∀ b, (E.hash160 b).length = 20) ∧ (∀ b, (rip b).length = 20)

omit [Fact n.Prime] in
theorem IntContract.short {E : Env n Ty} {A : IArith} (h : IntContract E A) {b : Bytes} {z : ℤ}
    (hz : A.intOf b = some z) : b.length ≤ 4 := by
  by_contra hl
  rw [h.2.1 b (by omega)] at hz
  exact absurd hz (by simp)

omit [Fact n.Prime] in
theorem IntContract.numOf_some {E : Env n Ty} {A : IArith} (h : IntContract E A) {b : Bytes}
    {k : ℕ} (hk : E.numOf b = some k) : A.intOf b = some (k : ℤ) := by
  rw [h.1 b] at hk
  cases hb : A.intOf b with
  | none => rw [hb] at hk; exact absurd hk (by simp)
  | some z =>
    rw [hb] at hk
    simp only [Option.bind_some] at hk
    by_cases hz : 0 ≤ z
    · rw [if_pos hz] at hk
      have := Option.some.inj hk
      rw [← this, Int.toNat_of_nonneg hz]
    · rw [if_neg hz] at hk; exact absurd hk (by simp)

omit [Fact n.Prime] in
theorem IntContract.numOf_ofInt {E : Env n Ty} {A : IArith} (h : IntContract E A) (z : ℤ)
    (h0 : 0 ≤ z) (hz : z < 2 ^ 31) : E.numOf (A.ofInt z) = some z.toNat := by
  rw [h.1, h.2.2.2, if_pos (by rw [abs_of_nonneg h0]; exact hz)]
  simp [h0]

/-! ### The opcodes -/

/-- An opcode of the picks: one of the model's, or `OP_RIPEMD160`, the signed `OP_ADD`, `OP_SUB`,
`OP_ABS`, `OP_2DUP`, `OP_3DUP`. -/
inductive IOp
  | base (o : Op)
  | ripemd160
  | add
  | sub
  | abs
  | twoDup
  | threeDup
deriving DecidableEq

def IOp.bytes : IOp → Bytes
  | .base o => o.bytes
  | .ripemd160 => [0xa6]
  | .add => [0x93]
  | .sub => [0x94]
  | .abs => [0x90]
  | .twoDup => [0x6e]
  | .threeDup => [0x6f]

/-- One opcode. -/
noncomputable def istep (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes) : IOp → State → Option State
  | .base o, st => stepOp E o st
  | .ripemd160, ⟨a :: s, sep⟩ => some ⟨rip a :: s, sep⟩
  | .add, ⟨b :: a :: s, sep⟩ =>
      (A.intOf a).bind fun x => (A.intOf b).map fun y => ⟨A.ofInt (x + y) :: s, sep⟩
  | .sub, ⟨b :: a :: s, sep⟩ =>
      (A.intOf a).bind fun x => (A.intOf b).map fun y => ⟨A.ofInt (x - y) :: s, sep⟩
  | .abs, ⟨a :: s, sep⟩ => (A.intOf a).map fun x => ⟨A.ofInt |x| :: s, sep⟩
  | .twoDup, ⟨b :: a :: s, sep⟩ => some ⟨b :: a :: b :: a :: s, sep⟩
  | .threeDup, ⟨c :: b :: a :: s, sep⟩ => some ⟨c :: b :: a :: c :: b :: a :: s, sep⟩
  | _, _ => none

noncomputable def irun (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes) :
    List IOp → State → Option State
  | [], st => some st
  | o :: os, st => (istep E A rip o st).bind (irun E A rip os)

theorem irun_append (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes) (a b : List IOp)
    (st : State) : irun E A rip (a ++ b) st = (irun E A rip a st).bind (irun E A rip b) := by
  induction a generalizing st with
  | nil => rfl
  | cons o os ih =>
    simp only [List.cons_append, irun]
    cases istep E A rip o st with
    | none => rfl
    | some st' => simpa using ih st'

theorem irun_base (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes) (ops : List Op) (st : State) :
    irun E A rip (ops.map IOp.base) st = run E ops st := by
  induction ops generalizing st with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, irun, istep, run]
    cases stepOp E o st with
    | none => rfl
    | some st' => simpa using ih st'

/-! ### The blocks of the picks -/

/-- The value of a join, from the witness numbers of the group's copies, `j = 0, 1, (2)`. -/
def joinVal : ℕ → List ℤ → ℤ
  | 2, [w0, w1] => |w0 - w1|
  | 3, [w0, w1, w2] => w0 + w1 - w2
  | 4, [w0, w1, w2] => w0 - w1 + w2
  | _, _ => -1

/-- How many copies a group of a join has: two for `2`, three for `3` and `4`. -/
def ncopies (kind : ℕ) : ℕ := if kind = 2 then 2 else 3

def joinOps : ℕ → List IOp
  | 2 => [.twoDup, .sub, .abs]
  | 3 => [.threeDup, .sub, .add]
  | _ => [.threeDup, .sub, .sub]

/-- One block of the picks. -/
inductive TStep
  | fetch (d : ℕ)
  | join (kind : ℕ)
  | vroll
  | tagchk (d : ℕ)
  | hchk (d : ℕ)

def TStep.ops : TStep → List IOp
  | .fetch d => [.base (.num d), .base .roll]
  | .join k => joinOps k
  | .vroll => [.base .roll]
  | .tagchk d => [.base (.num d), .base .roll, .ripemd160, .base .equalVerify]
  | .hchk d => [.base (.num d), .base .pick, .base .hash160, .base .equalVerify]

def stepsOps (ss : List TStep) : List IOp := ss.flatMap TStep.ops

/-! ### The program, as `ilock.script_of` writes it -/

/-- A witness item under the pool, by name: a group's tag, a gate's four items, a position's
index. -/
inductive TLabel
  | tag (g : ℕ)
  | gT (i : ℕ)
  | gA (i : ℕ)
  | gH (i : ℕ)
  | gB (i : ℕ)
  | idx (i : ℕ)
deriving DecidableEq

/-- An event, resolved: a group's tag check, with the join's kind and the positions of the group's
lookups for its copies `j = 0, 1, (2)`; a lookup with a copy, of group `g`, copy `j`, at position
`p`; a lookup with an index of its own, at position `p`. -/
inductive REv
  | grp (g kind : ℕ) (qs : List ℕ)
  | look (g j p : ℕ)
  | free (p : ℕ)
deriving DecidableEq

/-- The count that the script keeps: the copies above the pool, the commitments left, and the
items under the pool, bottom first. -/
structure TGen where
  top : ℕ
  pool : ℕ
  below : List TLabel

/-- The depth of an item under the pool, as `ilock.script_of` computes it. -/
def TGen.depth (G : TGen) (l : TLabel) : ℕ := G.top + G.pool + (G.below.length - 1 - G.below.idxOf l)

/-- The fetches of a group's indexes. -/
def genFetches (G : TGen) : List ℕ → List TStep × TGen
  | [] => ([], G)
  | q :: qs =>
    let r := genFetches ⟨G.top + 1, G.pool, G.below.erase (.idx q)⟩ qs
    (.fetch (G.depth (.idx q)) :: r.1, r.2)

/-- The blocks of one event and the count after it. -/
def genEv (G : TGen) : REv → List TStep × TGen
  | .grp g kind qs =>
    let G1 := (genFetches G qs).2
    let G2 : TGen := ⟨G1.top + 1, G1.pool - 1, G1.below⟩
    ((genFetches G qs).1 ++ [.join kind, .vroll, .tagchk (G2.depth (.tag g))],
      ⟨G1.top, G1.pool - 1, G1.below.erase (.tag g)⟩)
  | .look _ _ p =>
    let G2 : TGen := ⟨G.top, G.pool - 1, G.below⟩
    ([.vroll, .hchk (G2.depth (.gH p))], ⟨G.top - 1, G.pool - 1, G.below⟩)
  | .free p =>
    let G2 : TGen := ⟨G.top + 1, G.pool - 1, G.below.erase (.idx p)⟩
    ([.fetch (G.depth (.idx p)), .vroll, .hchk (G2.depth (.gH p))],
      ⟨G.top, G.pool - 1, G.below.erase (.idx p)⟩)

/-- The blocks of the events and the count at the end. -/
def genEvs (G : TGen) : List REv → List TStep × TGen
  | [] => ([], G)
  | e :: es =>
    let r := genEv G e
    let r2 := genEvs r.2 es
    (r.1 ++ r2.1, r2.2)

/-- The items under the pool at the start, bottom first: the tags of groups `0 .. G - 1`, then for
positions `h - 1` down to `0` the items `T A H B` of the gate and the position's index. -/
def below0 (ngroups h : ℕ) : List TLabel :=
  (List.range ngroups).map TLabel.tag ++
    (List.range h).reverse.flatMap fun i => [.gT i, .gA i, .gH i, .gB i, .idx i]

/-- The items left under the pool after the picks: the gates' items alone. -/
def belowEnd (h : ℕ) : List TLabel :=
  (List.range h).reverse.flatMap fun i => [.gT i, .gA i, .gH i, .gB i]

/-! ### One step at a time, on any stack -/

section steps

variable (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes)

theorem fetchStep_any (d : ℕ) (hd : d < 2 ^ 31) (s : List Bytes) (sep : ℕ) (st' : State)
    (h : irun E A rip (TStep.fetch d).ops ⟨s, sep⟩ = some st') :
    ∃ a, s[d]? = some a ∧ st' = ⟨a :: s.eraseIdx d, sep⟩ := by
  have : (TStep.fetch d).ops = [Op.num d, Op.roll].map IOp.base := rfl
  rw [this, irun_base] at h
  exact fetch_from_any E d hd s sep st' h

theorem vroll_any (z : Bytes) (s : List Bytes) (sep : ℕ) (st' : State)
    (h : irun E A rip TStep.vroll.ops ⟨z :: s, sep⟩ = some st') :
    ∃ k c, E.numOf z = some k ∧ s[k]? = some c ∧ st' = ⟨c :: s.eraseIdx k, sep⟩ := by
  have : TStep.vroll.ops = [Op.roll].map IOp.base := rfl
  rw [this, irun_base] at h
  exact plainRoll_from_any E z s sep st' h

theorem tagchk_any (d : ℕ) (hd : d < 2 ^ 31) (hd1 : 1 ≤ d) (c : Bytes) (s : List Bytes) (sep : ℕ)
    (st' : State) (h : irun E A rip (TStep.tagchk d).ops ⟨c :: s, sep⟩ = some st') :
    ∃ y, s[d - 1]? = some y ∧ rip y = c ∧ st' = ⟨s.eraseIdx (d - 1), sep⟩ := by
  have hn := E.numOf_ofNum d hd
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  cases hs : s[d']? with
  | none => simp [TStep.ops, irun, istep, stepOp, hn, hs] at h
  | some y =>
    simp only [TStep.ops, irun, istep, stepOp, hn, List.getElem?_cons_succ, hs, Option.bind_some,
      Option.map_some, List.eraseIdx_cons_succ] at h
    by_cases hc : c = rip y
    · rw [if_pos hc] at h
      exact ⟨y, by simpa using hs, hc.symm, by simpa using (Option.some.inj h).symm⟩
    · rw [if_neg hc] at h
      exact absurd h (by simp)

theorem hchk_any (d : ℕ) (hd : d < 2 ^ 31) (c : Bytes) (s : List Bytes) (sep : ℕ) (st' : State)
    (h : irun E A rip (TStep.hchk d).ops ⟨c :: s, sep⟩ = some st') :
    ∃ H, (c :: s)[d]? = some H ∧ E.hash160 H = c ∧ st' = ⟨s, sep⟩ := by
  have : (TStep.hchk d).ops = [Op.num d, Op.pick, Op.hash160, Op.equalVerify].map IOp.base := rfl
  rw [this, irun_base] at h
  exact test_from_any E d hd c s sep st' h

/-- The join of three copies, `OP_3DUP OP_SUB` and then `OP_ADD` or `OP_SUB`. -/
theorem join3_case (hA : IntContract E A) (kind : ℕ) (hk : kind = 3 ∨ kind = 4)
    (cs : List Bytes) (hcs : cs.length = ncopies kind) (s : List Bytes) (sep : ℕ) (st' : State)
    (h : irun E A rip (TStep.join kind).ops ⟨cs.reverse ++ s, sep⟩ = some st') :
    ∃ ws : List ℤ, List.Forall₂ (fun c w => A.intOf c = some w) cs ws ∧
      st' = ⟨A.ofInt (joinVal kind ws) :: (cs.reverse ++ s), sep⟩ := by
  have hn : ncopies kind = 3 := by rcases hk with rfl | rfl <;> rfl
  obtain ⟨c0, c1, c2, rfl⟩ : ∃ c0 c1 c2, cs = [c0, c1, c2] := by
    match cs, hcs.trans hn with
    | [c0, c1, c2], _ => exact ⟨c0, c1, c2, rfl⟩
  have hops : (TStep.join kind).ops = [.threeDup, .sub, if kind = 3 then .add else .sub] := by
    rcases hk with rfl | rfl <;> rfl
  rw [hops] at h
  cases h1 : A.intOf c1 with
  | none => simp [irun, istep, h1] at h
  | some w1 =>
    cases h2 : A.intOf c2 with
    | none => simp [irun, istep, h1, h2] at h
    | some w2 =>
      have hd : A.intOf (A.ofInt (w1 - w2)) =
          if |w1 - w2| < 2 ^ 31 then some (w1 - w2) else none := hA.2.2.2 _
      by_cases hb : |w1 - w2| < 2 ^ 31
      · rw [if_pos hb] at hd
        cases h0 : A.intOf c0 with
        | none => rcases hk with rfl | rfl <;> simp [irun, istep, h0, h1, h2, hd] at h
        | some w0 =>
          refine ⟨[w0, w1, w2], by simp [h0, h1, h2], ?_⟩
          rcases hk with rfl | rfl
          · simp only [irun, istep, h0, h1, h2, hd, if_true, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.cons_append, Option.bind_some, Option.map_some,
              Option.some.injEq] at h
            rw [← h]
            have e : w0 + w1 - w2 = w0 + (w1 - w2) := by ring
            simp [joinVal, e]
          · simp only [irun, istep, h0, h1, h2, hd, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.cons_append, Option.bind_some, Option.map_some,
              Option.some.injEq, show (4 : ℕ) ≠ 3 by decide, if_false] at h
            rw [← h]
            have e : w0 - w1 + w2 = w0 - (w1 - w2) := by ring
            simp [joinVal, e]
      · rw [if_neg hb] at hd
        rcases hk with rfl | rfl <;> simp [irun, istep, h1, h2, hd] at h

/-- **A join, on any stack.** Every copy reads as a number, the intermediate values are below
`2^31`, and the value of the join is pushed. The copies stay. -/
theorem join_any (hA : IntContract E A) (kind : ℕ) (hk : kind = 2 ∨ kind = 3 ∨ kind = 4)
    (cs : List Bytes) (hcs : cs.length = ncopies kind) (s : List Bytes) (sep : ℕ) (st' : State)
    (h : irun E A rip (TStep.join kind).ops ⟨cs.reverse ++ s, sep⟩ = some st') :
    ∃ ws : List ℤ, List.Forall₂ (fun c w => A.intOf c = some w) cs ws ∧
      st' = ⟨A.ofInt (joinVal kind ws) :: (cs.reverse ++ s), sep⟩ := by
  rcases hk with rfl | rfl | rfl
  · obtain ⟨c0, c1, rfl⟩ : ∃ c0 c1, cs = [c0, c1] := by
      match cs, hcs with
      | [c0, c1], _ => exact ⟨c0, c1, rfl⟩
    cases h0 : A.intOf c0 with
    | none => simp [TStep.ops, joinOps, irun, istep, h0] at h
    | some w0 =>
      cases h1 : A.intOf c1 with
      | none => simp [TStep.ops, joinOps, irun, istep, h0, h1] at h
      | some w1 =>
        have hd : A.intOf (A.ofInt (w0 - w1)) = if |w0 - w1| < 2 ^ 31 then some (w0 - w1) else none :=
          hA.2.2.2 _
        by_cases hb : |w0 - w1| < 2 ^ 31
        · rw [if_pos hb] at hd
          simp only [TStep.ops, joinOps, irun, istep, h0, h1, hd, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.cons_append,
            Option.bind_some, Option.map_some] at h
          refine ⟨[w0, w1], by simp [h0, h1], ?_⟩
          rw [← Option.some.inj h]
          simp [joinVal]
        · rw [if_neg hb] at hd
          simp [TStep.ops, joinOps, irun, istep, h0, h1, hd] at h
  · exact join3_case E A rip hA 3 (Or.inl rfl) cs hcs s sep st' h
  · exact join3_case E A rip hA 4 (Or.inr rfl) cs hcs s sep st' h

end steps

/-! ### The count of the generator -/

/-- The depth a block reads, `0` for those that read none. -/
def TStep.dep : TStep → ℕ
  | .fetch d => d
  | .tagchk d => d
  | .hchk d => d
  | _ => 0

theorem stepsOps_append (a b : List TStep) : stepsOps (a ++ b) = stepsOps a ++ stepsOps b := by
  simp [stepsOps, List.flatMap_append]

theorem stepsOps_cons (a : TStep) (b : List TStep) : stepsOps (a :: b) = a.ops ++ stepsOps b := by
  simp [stepsOps]

theorem genFetches_count : ∀ (qs : List ℕ) (G : TGen),
    (genFetches G qs).2.top = G.top + qs.length ∧ (genFetches G qs).2.pool = G.pool
  | [], G => by simp [genFetches]
  | q :: qs, G => by
    have := genFetches_count qs ⟨G.top + 1, G.pool, G.below.erase (.idx q)⟩
    simp only [genFetches, List.length_cons] at this ⊢
    exact ⟨by omega, this.2⟩

/-- Where a group's tag lies under the pool when it is fetched, counted from the pool. -/
def tagOff (G : TGen) : REv → ℕ
  | .grp g _ qs => (genFetches G qs).2.below.length - 1 - (genFetches G qs).2.below.idxOf (.tag g)
  | _ => 0

/-- **What the theorems ask of one event**, as a value the kernel can compute for an instance: a
join of a known kind with as many lookups as copies, the group's tag at least `K` places under the
pool when it is fetched, a copy on top for a lookup, a commitment counted as left, every depth below
`2^31`, and each item fetched or picked present under the pool. -/
def evOK (K : ℕ) (G : TGen) : REv → Bool
  | .grp g kind qs =>
    (kind == 2 || kind == 3 || kind == 4) && qs.length == ncopies kind && K ≤ tagOff G (.grp g kind qs) &&
      1 ≤ G.pool && (genEv G (.grp g kind qs)).1.all (fun s => s.dep < 2 ^ 31)
  | .look g j p => 1 ≤ G.top && 1 ≤ G.pool && (genEv G (.look g j p)).1.all (fun s => s.dep < 2 ^ 31)
  | .free p => 1 ≤ G.pool && (genEv G (.free p)).1.all (fun s => s.dep < 2 ^ 31)

def twf (K : ℕ) : TGen → List REv → Bool
  | _, [] => true
  | G, e :: es => evOK K G e && twf K (genEv G e).2 es

theorem forall2_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ a ∈ l1, ∃ b, R a b
  | _, _, .nil, a, h => by simp at h
  | _, _, .cons hr hl, a, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨_, hr⟩
    · exact forall2_left hl a h'

/-! ### Three parts of a stack -/

theorem get_three_ge (C P Y : List Bytes) (d : ℕ) (hd : C.length ≤ d) :
    (d - C.length < P.length ∧ (C ++ (P ++ Y))[d]? = P[d - C.length]? ∧
      (C ++ (P ++ Y)).eraseIdx d = C ++ (P.eraseIdx (d - C.length) ++ Y)) ∨
    (C.length + P.length ≤ d ∧ (C ++ (P ++ Y))[d]? = Y[d - C.length - P.length]? ∧
      (C ++ (P ++ Y)).eraseIdx d = C ++ (P ++ Y.eraseIdx (d - C.length - P.length))) := by
  have h1 : (C ++ (P ++ Y))[d]? = (P ++ Y)[d - C.length]? := List.getElem?_append_right hd
  have h2 : (C ++ (P ++ Y)).eraseIdx d = C ++ (P ++ Y).eraseIdx (d - C.length) :=
    List.eraseIdx_append_of_length_le hd _
  by_cases hp : d - C.length < P.length
  · left
    exact ⟨hp, by rw [h1, List.getElem?_append_left hp],
      by rw [h2, List.eraseIdx_append_of_lt_length hp]⟩
  · right
    refine ⟨by omega, ?_, ?_⟩
    · rw [h1, List.getElem?_append_right (by omega), Nat.sub_sub]
    · rw [h2, List.eraseIdx_append_of_length_le (by omega), Nat.sub_sub]

theorem get_three_lt (C P Y : List Bytes) (d : ℕ) (hd : d < C.length) :
    (C ++ (P ++ Y))[d]? = C[d]? ∧ (C ++ (P ++ Y)).eraseIdx d = C.eraseIdx d ++ (P ++ Y) :=
  ⟨List.getElem?_append_left hd, List.eraseIdx_append_of_lt_length hd _⟩

/-- An item of the stack at a depth past `C` and `P`: it lies in `Y`, and taking it leaves `C` and
`P` on top. -/
theorem get_three_past (C P Y : List Bytes) (d : ℕ) (hd : C.length + P.length ≤ d) :
    (C ++ (P ++ Y))[d]? = Y[d - C.length - P.length]? ∧
      (C ++ (P ++ Y)).eraseIdx d = C ++ (P ++ Y.eraseIdx (d - C.length - P.length)) := by
  rcases get_three_ge C P Y d (by omega) with ⟨hp, -, -⟩ | ⟨-, h1, h2⟩
  · omega
  · exact ⟨h1, h2⟩

/-! ### The count on any stack: each event takes at most one entry of `P` -/

/-! ### The witness by name -/

/-- The item named `a`, read from the witness laid out under `l`. -/
theorem rev_read (l : List TLabel) (hl : l.Nodup) (a : TLabel) (ha : a ∈ l) (v : TLabel → Bytes)
    (R : List Bytes) :
    (l.reverse.map v ++ R)[l.length - 1 - l.idxOf a]? = some (v a) ∧
      (l.reverse.map v ++ R).eraseIdx (l.length - 1 - l.idxOf a) = (l.erase a).reverse.map v ++ R := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
  have hn1 : a ∉ l1 := by
    intro h1
    have := List.nodup_append.mp hl
    exact this.2.2 a h1 a (by simp) rfl
  have hidx : (l1 ++ a :: l2).idxOf a = l1.length := by
    rw [List.idxOf_append_of_notMem hn1, List.idxOf_cons_self]
    simp
  have hlen : (l1 ++ a :: l2).length - 1 - (l1 ++ a :: l2).idxOf a = l2.length := by
    rw [hidx]; simp
  have herase : (l1 ++ a :: l2).erase a = l1 ++ l2 := by
    rw [List.erase_append_right _ hn1, List.erase_cons_head]
  rw [hlen, herase]
  have hsplit : (l1 ++ a :: l2).reverse.map v ++ R = l2.reverse.map v ++ (v a :: (l1.reverse.map v ++ R)) := by
    simp
  rw [hsplit]
  constructor
  · rw [List.getElem?_append_right (by simp)]
    simp
  · rw [List.eraseIdx_append_of_length_le (by simp)]
    simp

/-- **Reading a named item.** On a stack whose part under the pool is the witness laid out under `l`
up to a tail `t` that is not there, the item at the depth that the count gives for `a` is the item
named `a`, and taking it leaves the witness laid out under `l` less `a`, up to the same tail. -/
theorem named_read (l : List TLabel) (hl : l.Nodup) (a : TLabel) (ha : a ∈ l) (v : TLabel → Bytes)
    (R t X : List Bytes) (hX : X ++ t = l.reverse.map v ++ R) (x : Bytes)
    (hx : X[l.length - 1 - l.idxOf a]? = some x) :
    x = v a ∧ X.eraseIdx (l.length - 1 - l.idxOf a) ++ t = (l.erase a).reverse.map v ++ R := by
  obtain ⟨h1, h2⟩ := rev_read l hl a ha v R
  have hi : l.length - 1 - l.idxOf a < X.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hx
    exact absurd hx (by simp)
  have hz : (X ++ t)[l.length - 1 - l.idxOf a]? = some x := by
    rw [List.getElem?_append_left hi, hx]
  rw [hX, h1] at hz
  refine ⟨(Option.some.inj hz).symm, ?_⟩
  rw [← h2, ← hX, List.eraseIdx_append_of_lt_length hi]

/-! ### Lists without repeats -/

theorem nodup_idxOf_get : ∀ {l : List Bytes}, l.Nodup → ∀ {r : ℕ} {x : Bytes}, l[r]? = some x →
    l.idxOf x = r
  | [], _, r, x, h => by simp at h
  | a :: t, hl, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact List.idxOf_cons_self
  | a :: t, hl, r + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    have hx : x ∈ t := List.mem_of_getElem? h
    have hne : a ≠ x := fun e => (List.nodup_cons.mp hl).1 (e ▸ hx)
    have hb : (a == x) = false := by simpa using hne
    simp [List.idxOf_cons, hb, nodup_idxOf_get (List.nodup_cons.mp hl).2 h]

theorem nodup_erase_get : ∀ {l : List Bytes}, l.Nodup → ∀ {r : ℕ} {x : Bytes}, l[r]? = some x →
    l.erase x = l.eraseIdx r
  | [], _, r, x, h => by simp at h
  | a :: t, hl, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp
  | a :: t, hl, r + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    have hx : x ∈ t := List.mem_of_getElem? h
    have hne : a ≠ x := fun e => (List.nodup_cons.mp hl).1 (e ▸ hx)
    rw [List.erase_cons_tail (by simpa using hne), nodup_erase_get (List.nodup_cons.mp hl).2 h]
    rfl

/-! ### Claim 2: the walk of `ilock.run` -/

/-- The walk's state: the entries left, in the order of the stack; the witness number of each
position looked up; the positions looked up; and for each group checked, its join's kind, the
positions of its copies, the place of its tag's entry and the copies above the pool then. -/
structure TW where
  left : List Bytes
  w : ℕ → ℤ
  done : List ℕ
  grps : List (ℕ × List ℕ × ℕ × ℕ)

/-- One event of the walk, as `ilock.run` takes it: `byPos p` is the entry that position `p`
opens, `tagE g` the entry of group `g`'s tag. A position's witness number is the place of its entry
among those left, plus the copies above the pool. -/
def twalkEv (byPos tagE : ℕ → Bytes) (G : TGen) (S : TW) : REv → Option TW
  | .grp g kind qs =>
    if tagE g ∈ S.left then
      some ⟨S.left.erase (tagE g), S.w, S.done,
        (kind, qs, S.left.idxOf (tagE g), G.top + qs.length) :: S.grps⟩
    else none
  | .look _ _ p =>
    if byPos p ∈ S.left then
      some ⟨S.left.erase (byPos p), Function.update S.w p (S.left.idxOf (byPos p) + (G.top - 1)),
        p :: S.done, S.grps⟩
    else none
  | .free p =>
    if byPos p ∈ S.left then
      some ⟨S.left.erase (byPos p), Function.update S.w p (S.left.idxOf (byPos p) + G.top),
        p :: S.done, S.grps⟩
    else none

def twalkRun (byPos tagE : ℕ → Bytes) : TGen → TW → List REv → Option TW
  | _, S, [] => some S
  | G, S, e :: es => (twalkEv byPos tagE G S e).bind fun S' => twalkRun byPos tagE (genEv G e).2 S' es

/-- The joins hold: for each group, every copy's position was looked up, and the join of their
witness numbers, less the copies above the pool at the tag check, is the place of the tag's entry. -/
def twalkJoins (S : TW) : Bool :=
  S.grps.all fun x => x.2.1.all (fun q => decide (q ∈ S.done)) &&
    decide (joinVal x.1 (x.2.1.map S.w) - (x.2.2.2 : ℤ) = (x.2.2.1 : ℤ))

/-- **The walk.** From the pool in the order of the stack, the events of the schedule, the entry of
each position's opening and of each group's tag: the script's picks accept these openings and tags
exactly when the walk does (`tlock_sound`). -/
def twalk (G0 : TGen) (pool : List Bytes) (evs : List REv) (byPos tagE : ℕ → Bytes) : Bool :=
  match twalkRun byPos tagE G0 ⟨pool, fun _ => 0, [], []⟩ evs with
  | none => false
  | some S => twalkJoins S

/-- **The arrangements.** The pairs of an order of the spend's openings over the positions and an
aim of its tags at the groups that the walk accepts: `GE` the entries of the openings, `TE` those
of the tags. -/
def tarrangements (G0 : TGen) (pool : List Bytes) (evs : List REv) (GE TE : List Bytes) : ℕ :=
  ((orders (List.range GE.length)).flatMap fun σ => (orders (List.range TE.length)).map fun τ => (σ, τ)).countP
    fun x => twalk G0 pool evs (fun p => GE.getD (x.1.getD p 0) []) (fun g => TE.getD (x.2.getD g 0) [])

/-! ### What the theorems ask of the schedule: names and copies -/

/-- The positions of the copies on the stack, top first, after an event. -/
def cstep (cs : List ℕ) : REv → List ℕ
  | .grp _ _ qs => qs.reverse ++ cs
  | .look _ _ _ => cs.tail
  | .free _ => cs

def cstepEvs : List ℕ → List REv → List ℕ
  | cs, [] => cs
  | cs, e :: es => cstepEvs (cstep cs e) es

/-- Each item fetched or picked is under the pool by name, a group's lookups are different
positions, and a lookup with a copy takes the copy of its own position. -/
def labEv (G : TGen) (cs : List ℕ) : REv → Bool
  | .grp g _ qs => decide qs.Nodup && qs.all (fun q => decide (TLabel.idx q ∈ G.below)) &&
      decide (TLabel.tag g ∈ G.below)
  | .look _ _ p => cs.head? == some p && decide (TLabel.gH p ∈ G.below)
  | .free p => decide (TLabel.idx p ∈ G.below) && decide (TLabel.gH p ∈ G.below)

def labOK : TGen → List ℕ → List REv → Bool
  | _, _, [] => true
  | G, cs, e :: es => labEv G cs e && labOK (genEv G e).2 (cstep cs e) es

/-- What the honest run gives about the walk's state. -/
def TInv (E : Env n Ty) (A : IArith) (v : TLabel → Bytes) (S : TW) : Prop :=
  (∀ p ∈ S.done, ∃ k, E.numOf (v (.idx p)) = some k ∧ S.w p = k) ∧
  (∀ x ∈ S.grps, ∃ ws, List.Forall₂ (fun q w => A.intOf (v (.idx q)) = some w) x.2.1 ws ∧
    joinVal x.1 ws = ((x.2.2.2 + x.2.2.1 : ℕ) : ℤ))

theorem forall2_map_left {α β γ : Type*} {R : β → γ → Prop} (f : α → β) :
    ∀ (l : List α) (l2 : List γ), List.Forall₂ R (l.map f) l2 ↔ List.Forall₂ (fun a c => R (f a) c) l l2
  | [], l2 => by simp
  | a :: l, [] => by simp
  | a :: l, c :: l2 => by simp [forall2_map_left f l l2]

omit [Fact n.Prime] in
/-- The joins hold when the invariant holds and every copy was looked up. -/
theorem twalkJoins_of_inv (E : Env n Ty) (A : IArith) (hA : IntContract E A) (v : TLabel → Bytes) (S : TW) (hS : TInv E A v S)
    (hdone : ∀ x ∈ S.grps, ∀ q ∈ x.2.1, q ∈ S.done) : twalkJoins S = true := by
  simp only [twalkJoins, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rintro ⟨kind, qs, r, ab⟩ hx
  refine ⟨fun q hq => hdone _ hx q hq, ?_⟩
  obtain ⟨ws, hws, hj⟩ := hS.2 _ hx
  simp only at hws hj ⊢
  have hd : ∀ q ∈ qs, q ∈ S.done := hdone _ hx
  have hmap : qs.map S.w = ws := by
    clear hj hx
    induction hws with
    | nil => rfl
    | @cons q w qs ws hq _ ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih (fun q' hq' => hd q' (by simp [hq']))⟩
      obtain ⟨k, hk, hwk⟩ := hS.1 q (hd q (by simp))
      rw [hA.numOf_some hk] at hq
      rw [hwk, ← Option.some.inj hq]
  rw [hmap, hj]
  push_cast
  ring

section keep

variable (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes)

omit [Fact n.Prime] in
theorem long_not_num (hA : IntContract E A) {b : Bytes} (hb : b.length = 20) : E.numOf b = none := by
  rw [hA.1, hA.2.1 b (by omega)]
  rfl

/-- **The fetches of a group's indexes, on any stack.** On `C ++ P ++ Y`, with `C` of `top` items:
the fetched items `cs` lie on top in the order fetched, last on top. If one came from `P` it has 20
bytes; otherwise `P` is left whole. -/
theorem fetches_keep : ∀ (qs : List ℕ) (G : TGen) (C P Y : List Bytes) (sep : ℕ) (st' : State),
    C.length = G.top → (∀ p ∈ P, p.length = 20) →
    (∀ s ∈ (genFetches G qs).1, s.dep < 2 ^ 31) →
    irun E A rip (stepsOps (genFetches G qs).1) ⟨C ++ (P ++ Y), sep⟩ = some st' →
    ∃ cs P' Y' : List Bytes, st' = ⟨cs.reverse ++ (C ++ (P' ++ Y')), sep⟩ ∧ cs.length = qs.length ∧
      P'.Sublist P ∧ (∀ p ∈ P', p.length = 20) ∧ ((∀ c ∈ cs, c.length ≤ 4) → P' = P)
  | [], G, C, P, Y, sep, st', _, hP, _, h => by
    simp only [genFetches, stepsOps, List.flatMap_nil, irun, Option.some.injEq] at h
    exact ⟨[], P, Y, by simp [← h], rfl, List.Sublist.refl _, hP, fun _ => rfl⟩
  | q :: qs, G, C, P, Y, sep, st', hC, hP, hb, h => by
    simp only [genFetches] at h hb
    rw [stepsOps_cons, irun_append] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have hd : (G.depth (.idx q)) < 2 ^ 31 := hb (.fetch (G.depth (.idx q))) (by simp)
    obtain ⟨a, ha, rfl⟩ := fetchStep_any E A rip _ hd _ sep st1 h1
    have hge : C.length ≤ G.depth (.idx q) := by unfold TGen.depth; omega
    have hb' : ∀ s ∈ (genFetches ⟨G.top + 1, G.pool, G.below.erase (.idx q)⟩ qs).1,
        s.dep < 2 ^ 31 := fun s hs => hb s (by simp [hs])
    rcases get_three_ge C P Y _ hge with ⟨hp, hget, her⟩ | ⟨-, hget, her⟩
    · rw [her] at h2
      have ha20 : a.length = 20 := by
        rw [hget] at ha
        exact hP a (List.mem_of_getElem? ha)
      obtain ⟨cs, P', Y', rfl, hl, hs, hP', -⟩ := fetches_keep qs ⟨G.top + 1, G.pool, G.below.erase (.idx q)⟩
        (a :: C) (P.eraseIdx _) Y sep st' (by simp [hC]) (fun p hp' => hP p ((List.eraseIdx_sublist _ _).subset hp'))
        hb' (by simpa using h2)
      refine ⟨a :: cs, P', Y', by simp, by simp [hl], hs.trans (List.eraseIdx_sublist _ _), hP', ?_⟩
      intro hall
      have := hall a (by simp)
      omega
    · rw [her] at h2
      obtain ⟨cs, P', Y', rfl, hl, hs, hP', himp⟩ := fetches_keep qs ⟨G.top + 1, G.pool, G.below.erase (.idx q)⟩
        (a :: C) P _ sep st' (by simp [hC]) hP hb' (by simpa using h2)
      exact ⟨a :: cs, P', Y', by simp, by simp [hl], hs, hP',
        fun hall => himp (fun c hc => hall c (by simp [hc]))⟩

/-- After the variable roll, on `D ++ (P ++ Y)`: the item came from `D`, or from `P`, or from `Y`. -/
theorem vroll_three (D P Y : List Bytes) (k : ℕ) (c : Bytes) (hk : (D ++ (P ++ Y))[k]? = some c) :
    (k < D.length ∧ c ∈ D ∧ (D ++ (P ++ Y)).eraseIdx k = D.eraseIdx k ++ (P ++ Y)) ∨
    (∃ r, k = D.length + r ∧ r < P.length ∧ P[r]? = some c ∧
      (D ++ (P ++ Y)).eraseIdx k = D ++ (P.eraseIdx r ++ Y)) ∨
    (D.length + P.length ≤ k ∧ (D ++ (P ++ Y)).eraseIdx k =
      D ++ (P ++ Y.eraseIdx (k - D.length - P.length))) := by
  by_cases hD : k < D.length
  · obtain ⟨h1, h2⟩ := get_three_lt D P Y k hD
    rw [h1] at hk
    exact Or.inl ⟨hD, List.mem_of_getElem? hk, h2⟩
  · rcases get_three_ge D P Y k (by omega) with ⟨hp, h1, h2⟩ | ⟨hp, -, h2⟩
    · rw [h1] at hk
      exact Or.inr (Or.inl ⟨k - D.length, by omega, hp, hk, h2⟩)
    · exact Or.inr (Or.inr ⟨hp, h2⟩)

theorem genEv_grp_top (G : TGen) (g kind : ℕ) (qs : List ℕ) :
    (genEv G (.grp g kind qs)).2.top = G.top + qs.length ∧
      (genEv G (.grp g kind qs)).2.pool = G.pool - 1 := by
  have := genFetches_count qs G
  simp only [genEv]
  exact ⟨this.1, by rw [this.2]⟩

/-- **A group's tag check, on any stack.** At most one entry of `P` is taken, and the copies are
left on top, every one a number of at most four bytes. The tag is fetched from under `P` as long as
`P` exceeds the count by less than the tag's place (`htag`). -/
theorem grp_keep (hA : IntContract E A) (hD : DigestLengthContract E rip) (G : TGen) (g kind : ℕ)
    (qs : List ℕ) (hk : kind = 2 ∨ kind = 3 ∨ kind = 4) (hq : qs.length = ncopies kind)
    (C P Y : List Bytes) (hC : C.length = G.top) (hCs : ∀ c ∈ C, c.length ≤ 4)
    (hP : ∀ p ∈ P, p.length = 20) (htag : P.length + 1 ≤ G.pool + tagOff G (.grp g kind qs))
    (hb : ∀ s ∈ (genEv G (.grp g kind qs)).1, s.dep < 2 ^ 31) (sep : ℕ) (st' : State)
    (h : irun E A rip (stepsOps (genEv G (.grp g kind qs)).1) ⟨C ++ (P ++ Y), sep⟩ = some st') :
    ∃ C' P' Y' : List Bytes, st' = ⟨C' ++ (P' ++ Y'), sep⟩ ∧
      C'.length = (genEv G (.grp g kind qs)).2.top ∧ (∀ c ∈ C', c.length ≤ 4) ∧
      (∀ p ∈ P', p.length = 20) ∧ P'.Sublist P ∧ P.length ≤ P'.length + 1 := by
  obtain ⟨hG1t, hG1p⟩ := genFetches_count qs G
  set G1 := (genFetches G qs).2 with hG1
  simp only [genEv] at h hb ⊢
  rw [stepsOps_append, irun_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cs, P1, Y1, rfl, hcl, hs1, hP1, himp⟩ := fetches_keep E A rip qs G C P Y sep st1 hC hP
    (fun s hs => hb s (by simp [hs])) h1
  rw [stepsOps_cons, irun_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨ws, hws, rfl⟩ := join_any E A rip hA kind hk cs (by rw [hcl, hq]) _ sep st2 h3
  have hcs : ∀ c ∈ cs, c.length ≤ 4 := by
    intro c hc
    obtain ⟨w, hw⟩ := forall2_left hws c hc
    exact hA.short hw
  obtain rfl := himp hcs
  rw [stepsOps_cons, irun_append] at h4
  obtain ⟨st3, h5, h6⟩ := Option.bind_eq_some_iff.mp h4
  set D := cs.reverse ++ C with hDdef
  have hDl : D.length = G1.top := by
    simp only [hDdef, List.length_append, List.length_reverse, hcl, hC, hG1t]; omega
  have hDs : ∀ c ∈ D, c.length ≤ 4 := by
    intro c hc
    rcases List.mem_append.mp hc with h' | h'
    · exact hcs c (List.mem_reverse.mp h')
    · exact hCs c h'
  have hstk : cs.reverse ++ (C ++ (P1 ++ Y1)) = D ++ (P1 ++ Y1) := by simp [hDdef]
  rw [hstk] at h5
  obtain ⟨k, c, -, hkc, rfl⟩ := vroll_any E A rip _ _ sep st3 h5
  have hdt := hb _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_singleton_self _))))
  simp only [TStep.dep] at hdt
  simp only [stepsOps, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h6
  obtain ⟨y, hy, hry, rfl⟩ := tagchk_any E A rip _ hdt (by simp only [TGen.depth]; omega) c _ sep st' h6
  have hoff : tagOff G (.grp g kind qs) = G1.below.length - 1 - G1.below.idxOf (.tag g) := rfl
  have hdtv : TGen.depth ⟨G1.top + 1, G1.pool - 1, G1.below⟩ (.tag g) - 1 =
      G1.top + (G.pool - 1) + tagOff G (.grp g kind qs) := by
    unfold TGen.depth
    simp only
    rw [hoff, hG1p]
    omega
  rw [hdtv] at hy ⊢
  have hc20 : c.length = 20 := by rw [← hry]; exact hD.2 y
  rcases vroll_three D P1 Y1 k c hkc with ⟨-, hcD, -⟩ | ⟨r, -, hr, -, her⟩ | ⟨-, her⟩
  · have := hDs c hcD
    omega
  · rw [her] at hy ⊢
    have hpast : D.length + (P1.eraseIdx r).length ≤
        G1.top + (G.pool - 1) + tagOff G (.grp g kind qs) := by
      rw [List.length_eraseIdx_of_lt hr, hDl]
      omega
    rw [(get_three_past D (P1.eraseIdx r) Y1 _ hpast).2]
    refine ⟨D, P1.eraseIdx r, _, rfl, by rw [hDl], hDs,
      fun p hp' => hP1 p ((List.eraseIdx_sublist _ _).subset hp'),
      (List.eraseIdx_sublist _ _).trans hs1, ?_⟩
    rw [List.length_eraseIdx_of_lt hr]
    omega
  · rw [her] at hy ⊢
    have hpast : D.length + P1.length ≤ G1.top + (G.pool - 1) + tagOff G (.grp g kind qs) := by
      rw [hDl]
      omega
    rw [(get_three_past D P1 _ _ hpast).2]
    exact ⟨D, P1, _, rfl, by rw [hDl], hDs, hP1, hs1, by omega⟩

/-- **A lookup with a copy, on any stack.** The copy on top is used up; at most one entry of `P` is
taken. -/
theorem look_keep (hD : DigestLengthContract E rip) (G : TGen) (g j p : ℕ)
    (C P Y : List Bytes) (hC : C.length = G.top) (htop : 1 ≤ G.top) (hCs : ∀ c ∈ C, c.length ≤ 4)
    (hP : ∀ x ∈ P, x.length = 20) (hb : ∀ s ∈ (genEv G (.look g j p)).1, s.dep < 2 ^ 31)
    (sep : ℕ) (st' : State)
    (h : irun E A rip (stepsOps (genEv G (.look g j p)).1) ⟨C ++ (P ++ Y), sep⟩ = some st') :
    ∃ C' P' Y' : List Bytes, st' = ⟨C' ++ (P' ++ Y'), sep⟩ ∧
      C'.length = (genEv G (.look g j p)).2.top ∧ (∀ c ∈ C', c.length ≤ 4) ∧
      (∀ x ∈ P', x.length = 20) ∧ P'.Sublist P ∧ P.length ≤ P'.length + 1 := by
  obtain ⟨w, C0, rfl⟩ : ∃ w C0, C = w :: C0 := by
    cases C with
    | nil => simp at hC; omega
    | cons w C0 => exact ⟨w, C0, rfl⟩
  simp only [genEv, stepsOps, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h hb ⊢
  rw [irun_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k, c, -, hkc, rfl⟩ := vroll_any E A rip w _ sep st1 (by simpa using h1)
  have hd := hb (.hchk (TGen.depth ⟨G.top, G.pool - 1, G.below⟩ (.gH p))) (by simp)
  simp only [TStep.dep] at hd
  obtain ⟨H, -, hH, rfl⟩ := hchk_any E A rip _ hd c _ sep st' h2
  have hc20 : c.length = 20 := by rw [← hH]; exact hD.1 H
  have hC0 : ∀ x ∈ C0, x.length ≤ 4 := fun x hx => hCs x (by simp [hx])
  rcases vroll_three C0 P Y k c hkc with ⟨-, hcD, -⟩ | ⟨r, -, hr, -, her⟩ | ⟨-, her⟩
  · have := hC0 c hcD
    omega
  · rw [her]
    refine ⟨C0, P.eraseIdx r, Y, rfl, by simp at hC; omega, hC0,
      fun x hx => hP x ((List.eraseIdx_sublist _ _).subset hx), List.eraseIdx_sublist _ _, ?_⟩
    rw [List.length_eraseIdx_of_lt hr]
    omega
  · rw [her]
    exact ⟨C0, P, _, rfl, by simp at hC; omega, hC0, hP, List.Sublist.refl _, by omega⟩

/-- **A lookup with an index of its own, on any stack.** If the index is fetched from `P`, it has
20 bytes and is no number, and the roll ends the run. At most one entry of `P` is taken. -/
theorem free_keep (hA : IntContract E A) (hD : DigestLengthContract E rip) (G : TGen) (p : ℕ)
    (C P Y : List Bytes) (hC : C.length = G.top) (hCs : ∀ c ∈ C, c.length ≤ 4)
    (hP : ∀ x ∈ P, x.length = 20) (hb : ∀ s ∈ (genEv G (.free p)).1, s.dep < 2 ^ 31)
    (sep : ℕ) (st' : State)
    (h : irun E A rip (stepsOps (genEv G (.free p)).1) ⟨C ++ (P ++ Y), sep⟩ = some st') :
    ∃ C' P' Y' : List Bytes, st' = ⟨C' ++ (P' ++ Y'), sep⟩ ∧
      C'.length = (genEv G (.free p)).2.top ∧ (∀ c ∈ C', c.length ≤ 4) ∧
      (∀ x ∈ P', x.length = 20) ∧ P'.Sublist P ∧ P.length ≤ P'.length + 1 := by
  simp only [genEv, stepsOps, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h hb ⊢
  rw [irun_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  have hd1 := hb (.fetch (G.depth (.idx p))) (by simp)
  simp only [TStep.dep] at hd1
  obtain ⟨a, ha, rfl⟩ := fetchStep_any E A rip _ hd1 _ sep st1 h1
  rw [irun_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  have hge : C.length ≤ G.depth (.idx p) := by unfold TGen.depth; omega
  rcases get_three_ge C P Y _ hge with ⟨hp, hget, her⟩ | ⟨-, -, her⟩
  · rw [hget] at ha
    have ha20 := hP a (List.mem_of_getElem? ha)
    obtain ⟨k, -, hk, -, -⟩ := vroll_any E A rip a _ sep st2 h3
    rw [long_not_num E A hA ha20] at hk
    exact absurd hk (by simp)
  · rw [her] at h3
    obtain ⟨k, c, -, hkc, rfl⟩ := vroll_any E A rip a _ sep st2 h3
    have hd := hb (.hchk (TGen.depth ⟨G.top + 1, G.pool - 1, G.below.erase (.idx p)⟩ (.gH p)))
      (by simp)
    simp only [TStep.dep] at hd
    obtain ⟨H, -, hH, rfl⟩ := hchk_any E A rip _ hd c _ sep st' h4
    have hc20 : c.length = 20 := by rw [← hH]; exact hD.1 H
    rcases vroll_three C P _ k c hkc with ⟨-, hcD, -⟩ | ⟨r, -, hr, -, her2⟩ | ⟨-, her2⟩
    · have := hCs c hcD
      omega
    · rw [her2]
      refine ⟨C, P.eraseIdx r, _, rfl, by simp [hC], hCs,
        fun x hx => hP x ((List.eraseIdx_sublist _ _).subset hx), List.eraseIdx_sublist _ _, ?_⟩
      rw [List.length_eraseIdx_of_lt hr]
      omega
    · rw [her2]
      exact ⟨C, P, _, rfl, by simp [hC], hCs, hP, List.Sublist.refl _, by omega⟩

theorem genEv_pool (G : TGen) (e : REv) : (genEv G e).2.pool = G.pool - 1 := by
  cases e with
  | grp g kind qs => exact (genEv_grp_top G g kind qs).2
  | look g j p => rfl
  | free p => rfl

theorem evOK_pool {K : ℕ} {G : TGen} {e : REv} (he : evOK K G e = true) : 1 ≤ G.pool := by
  cases e with
  | grp g kind qs =>
    simp only [evOK, Bool.and_eq_true, decide_eq_true_eq] at he; exact he.1.2
  | look g j p =>
    simp only [evOK, Bool.and_eq_true, decide_eq_true_eq] at he; exact he.1.2
  | free p =>
    simp only [evOK, Bool.and_eq_true, decide_eq_true_eq] at he; exact he.1

/-- One event on any stack, from `evOK`. -/
theorem ev_keep (hA : IntContract E A) (hD : DigestLengthContract E rip) (K : ℕ) (G : TGen)
    (e : REv) (he : evOK K G e = true) (C P Y : List Bytes) (hC : C.length = G.top)
    (hCs : ∀ c ∈ C, c.length ≤ 4) (hP : ∀ x ∈ P, x.length = 20) (hK : P.length + 1 ≤ G.pool + K)
    (sep : ℕ) (st' : State)
    (h : irun E A rip (stepsOps (genEv G e).1) ⟨C ++ (P ++ Y), sep⟩ = some st') :
    ∃ C' P' Y' : List Bytes, st' = ⟨C' ++ (P' ++ Y'), sep⟩ ∧
      C'.length = (genEv G e).2.top ∧ (∀ c ∈ C', c.length ≤ 4) ∧
      (∀ x ∈ P', x.length = 20) ∧ P'.Sublist P ∧ P.length ≤ P'.length + 1 := by
  cases e with
  | grp g kind qs =>
    simp only [evOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true] at he
    obtain ⟨⟨⟨⟨hk, hq⟩, hoff⟩, -⟩, hb⟩ := he
    exact grp_keep E A rip hA hD G g kind qs (by tauto) hq C P Y hC hCs hP (by omega) hb sep st' h
  | look g j p =>
    simp only [evOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
    exact look_keep E A rip hD G g j p C P Y hC he.1.1 hCs hP he.2 sep st' h
  | free p =>
    simp only [evOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
    exact free_keep E A rip hA hD G p C P Y hC hCs hP he.2 sep st' h

/-- **The count, for all events.** On `C ++ P ++ Y` with the copies of the count on top: at the end
`P'` is left on top under the copies, a part of `P` shorter by at most the number of events. The
bound `P.length + (events left) ≤ pool + K`, with every tag at least `K` places under the pool
(`twf K`), keeps every tag's fetch under `P` however many earlier rolls went below it. -/
theorem evs_keep (hA : IntContract E A) (hD : DigestLengthContract E rip) (K : ℕ) :
    ∀ (evs : List REv) (G : TGen) (C P Y : List Bytes) (sep : ℕ) (st' : State),
      twf K G evs = true → C.length = G.top → (∀ c ∈ C, c.length ≤ 4) →
      (∀ x ∈ P, x.length = 20) → P.length + evs.length ≤ G.pool + K →
      irun E A rip (stepsOps (genEvs G evs).1) ⟨C ++ (P ++ Y), sep⟩ = some st' →
      ∃ C' P' Y' : List Bytes, st' = ⟨C' ++ (P' ++ Y'), sep⟩ ∧
        C'.length = (genEvs G evs).2.top ∧ P'.Sublist P ∧ P.length ≤ P'.length + evs.length
  | [], G, C, P, Y, sep, st', _, hC, _, _, _, h => by
    simp only [genEvs, stepsOps, List.flatMap_nil, irun, Option.some.injEq] at h
    exact ⟨C, P, Y, h.symm, hC, List.Sublist.refl _, by simp⟩
  | e :: es, G, C, P, Y, sep, st', hw, hC, hCs, hP, hK, h => by
    simp only [twf, Bool.and_eq_true] at hw
    obtain ⟨he, hw'⟩ := hw
    simp only [genEvs] at h ⊢
    rw [stepsOps_append, irun_append] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨C1, P1, Y1, rfl, hC1, hC1s, hP1, hs1, hl1⟩ :=
      ev_keep E A rip hA hD K G e he C P Y hC hCs hP (by simp at hK; omega) sep st1 h1
    have hpool := genEv_pool G e
    have hp1 := evOK_pool he
    obtain ⟨C2, P2, Y2, rfl, hC2, hs2, hl2⟩ := evs_keep hA hD K es (genEv G e).2 C1 P1 Y1 sep st'
      hw' hC1 hC1s hP1 (by have := hs1.length_le; simp at hK; omega) h2
    exact ⟨C2, P2, Y2, rfl, hC2, hs2.trans hs1, by simp; omega⟩

/-! ### The honest path: what each event reads when the count is exact -/

theorem genFetches_below : ∀ (qs : List ℕ) (G : TGen),
    (genFetches G qs).2.below = qs.foldl (fun b q => b.erase (.idx q)) G.below
  | [], G => rfl
  | q :: qs, G => by
    simp only [genFetches, List.foldl_cons]
    exact genFetches_below qs _

theorem foldl_erase_nodup : ∀ (qs : List ℕ) (b : List TLabel), b.Nodup →
    (qs.foldl (fun b q => b.erase (.idx q)) b).Nodup
  | [], _, h => h
  | _ :: qs, _, h => foldl_erase_nodup qs _ (h.erase _)

theorem foldl_erase_mem : ∀ (qs : List ℕ) (b : List TLabel) (a : TLabel), a ∈ b →
    (∀ q ∈ qs, a ≠ .idx q) → a ∈ qs.foldl (fun b q => b.erase (.idx q)) b
  | [], b, a, h, _ => h
  | q :: qs, b, a, h, hq =>
    foldl_erase_mem qs _ a ((List.mem_erase_of_ne (hq q (by simp))).mpr h)
      (fun q' hq' => hq q' (by simp [hq']))

/-- **The fetches of a group's indexes, honest.** With the count exact (`C` of `top` items, `P` of
`pool`) and the part under the pool a prefix of the witness by name, the fetches read the group's
indexes by name, in order. -/
theorem fetches_honest (v : TLabel → Bytes) (R t : List Bytes) :
    ∀ (qs : List ℕ) (G : TGen) (C P X : List Bytes) (sep : ℕ) (st' : State),
    C.length = G.top → P.length = G.pool → X ++ t = G.below.reverse.map v ++ R → G.below.Nodup →
    qs.Nodup → (∀ q ∈ qs, TLabel.idx q ∈ G.below) →
    (∀ s ∈ (genFetches G qs).1, s.dep < 2 ^ 31) →
    irun E A rip (stepsOps (genFetches G qs).1) ⟨C ++ (P ++ X), sep⟩ = some st' →
    ∃ X' : List Bytes, X' ++ t = (genFetches G qs).2.below.reverse.map v ++ R ∧
      st' = ⟨((qs.map fun q => v (.idx q)).reverse ++ C) ++ (P ++ X'), sep⟩
  | [], G, C, P, X, sep, st', _, _, hX, _, _, _, _, h => by
    simp only [genFetches, stepsOps, List.flatMap_nil, irun, Option.some.injEq] at h
    exact ⟨X, hX, by simp [← h]⟩
  | q :: qs, G, C, P, X, sep, st', hC, hP, hX, hnd, hqs, hin, hb, h => by
    simp only [genFetches] at h hb
    rw [stepsOps_cons, irun_append] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have hd : (G.depth (.idx q)) < 2 ^ 31 := hb (.fetch (G.depth (.idx q))) (by simp)
    obtain ⟨a, ha, rfl⟩ := fetchStep_any E A rip _ hd _ sep st1 h1
    have hpast : C.length + P.length ≤ G.depth (.idx q) := by unfold TGen.depth; omega
    obtain ⟨hget, her⟩ := get_three_past C P X _ hpast
    have hoff : G.depth (.idx q) - C.length - P.length = G.below.length - 1 - G.below.idxOf (.idx q) := by
      unfold TGen.depth; omega
    rw [hget, hoff] at ha
    rw [her, hoff] at h2
    obtain ⟨rfl, hX1⟩ := named_read G.below hnd (.idx q) (hin q (by simp)) v R t X hX a ha
    have hqs' := List.nodup_cons.mp hqs
    obtain ⟨X', hX', rfl⟩ := fetches_honest v R t qs ⟨G.top + 1, G.pool, G.below.erase (.idx q)⟩
      (v (.idx q) :: C) P _ sep st' (by simp [hC]) hP hX1 (hnd.erase _) hqs'.2
      (fun q' hq' => (List.mem_erase_of_ne (by simp; intro e; exact hqs'.1 (e ▸ hq'))).mpr
        (hin q' (by simp [hq'])))
      (fun s hs => hb s (by simp [hs])) (by simpa using h2)
    exact ⟨X', hX', by simp⟩

/-- **A group's tag check, honest.** The join of the indexes read by name lands, past the copies,
on the place `r` of an entry of `P`, which is `RIPEMD160` of the group's tag read by name; or the
roll took an item from under `P`, and `P` is left whole. -/
theorem grp_honest (hA : IntContract E A) (hD : DigestLengthContract E rip) (v : TLabel → Bytes)
    (R t : List Bytes) (G : TGen) (g kind : ℕ) (qs : List ℕ) (hk : kind = 2 ∨ kind = 3 ∨ kind = 4)
    (hq : qs.length = ncopies kind) (C P X : List Bytes) (hC : C.length = G.top)
    (hCs : ∀ c ∈ C, c.length ≤ 4) (hPl : P.length = G.pool) (_hP : ∀ p ∈ P, p.length = 20)
    (hX : X ++ t = G.below.reverse.map v ++ R) (hnd : G.below.Nodup) (hqn : qs.Nodup)
    (hin : ∀ q ∈ qs, TLabel.idx q ∈ G.below) (htg : TLabel.tag g ∈ G.below)
    (htag : 1 ≤ tagOff G (.grp g kind qs))
    (hb : ∀ s ∈ (genEv G (.grp g kind qs)).1, s.dep < 2 ^ 31) (sep : ℕ) (st' : State)
    (h : irun E A rip (stepsOps (genEv G (.grp g kind qs)).1) ⟨C ++ (P ++ X), sep⟩ = some st') :
    (∃ (ws : List ℤ) (r : ℕ), List.Forall₂ (fun c w => A.intOf c = some w)
        (qs.map fun q => v (.idx q)) ws ∧
      joinVal kind ws = ((G.top + qs.length + r : ℕ) : ℤ) ∧ r < P.length ∧
      P[r]? = some (rip (v (.tag g))) ∧
      ∃ X' : List Bytes, X' ++ t = (genEv G (.grp g kind qs)).2.below.reverse.map v ++ R ∧
        st' = ⟨((qs.map fun q => v (.idx q)).reverse ++ C) ++ (P.eraseIdx r ++ X'), sep⟩) ∨
    (∃ C' Y' : List Bytes, st' = ⟨C' ++ (P ++ Y'), sep⟩ ∧
      C'.length = (genEv G (.grp g kind qs)).2.top ∧ ∀ c ∈ C', c.length ≤ 4) := by
  obtain ⟨hG1t, hG1p⟩ := genFetches_count qs G
  set G1 := (genFetches G qs).2 with hG1
  have hb0 := hb
  simp only [genEv] at h hb ⊢
  rw [stepsOps_append, irun_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨X1, hX1, rfl⟩ := fetches_honest E A rip v R t qs G C P X sep st1 hC hPl hX hnd hqn hin
    (fun s hs => hb s (by simp [hs])) h1
  set cs := qs.map fun q => v (.idx q) with hcsdef
  rw [stepsOps_cons, irun_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  have hcl : cs.length = ncopies kind := by simp [hcsdef, hq]
  have h3' : irun E A rip (TStep.join kind).ops ⟨cs.reverse ++ (C ++ (P ++ X1)), sep⟩ = some st2 := by
    simpa using h3
  obtain ⟨ws, hws, rfl⟩ := join_any E A rip hA kind hk cs hcl _ sep st2 h3'
  have hcs : ∀ c ∈ cs, c.length ≤ 4 := by
    intro c hc
    obtain ⟨w, hw⟩ := forall2_left hws c hc
    exact hA.short hw
  rw [stepsOps_cons, irun_append] at h4
  obtain ⟨st3, h5, h6⟩ := Option.bind_eq_some_iff.mp h4
  set D := cs.reverse ++ C with hDdef
  have hDl : D.length = G1.top := by
    simp only [hDdef, List.length_append, List.length_reverse, hcl, hC, hG1t, ← hq]; omega
  have hDs : ∀ c ∈ D, c.length ≤ 4 := by
    intro c hc
    rcases List.mem_append.mp hc with h' | h'
    · exact hcs c (List.mem_reverse.mp h')
    · exact hCs c h'
  have hstk : cs.reverse ++ (C ++ (P ++ X1)) = D ++ (P ++ X1) := by simp [hDdef]
  rw [hstk] at h5
  obtain ⟨k, c, hkn, hkc, rfl⟩ := vroll_any E A rip _ _ sep st3 h5
  -- the value of the join is k
  have hJ : 0 ≤ joinVal kind ws ∧ (k : ℤ) = joinVal kind ws := by
    rw [hA.1, hA.2.2.2] at hkn
    by_cases hb1 : |joinVal kind ws| < 2 ^ 31
    · rw [if_pos hb1] at hkn
      simp only [Option.bind_some] at hkn
      by_cases h0 : 0 ≤ joinVal kind ws
      · rw [if_pos h0] at hkn
        refine ⟨h0, ?_⟩
        rw [← Option.some.inj hkn, Int.toNat_of_nonneg h0]
      · rw [if_neg h0] at hkn; exact absurd hkn (by simp)
    · rw [if_neg hb1] at hkn; exact absurd hkn (by simp)
  have hdt := hb _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_singleton_self _))))
  simp only [TStep.dep] at hdt
  simp only [stepsOps, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h6
  obtain ⟨y, hy, hry, rfl⟩ := tagchk_any E A rip _ hdt (by simp only [TGen.depth]; omega) c _ sep st' h6
  have hoff : tagOff G (.grp g kind qs) = G1.below.length - 1 - G1.below.idxOf (.tag g) := rfl
  have hdtv : TGen.depth ⟨G1.top + 1, G1.pool - 1, G1.below⟩ (.tag g) - 1 =
      G1.top + (G.pool - 1) + tagOff G (.grp g kind qs) := by
    unfold TGen.depth
    simp only
    rw [hoff, hG1p]
    omega
  rw [hdtv] at hy ⊢
  have hc20 : c.length = 20 := by rw [← hry]; exact hD.2 y
  have hnd1 : G1.below.Nodup := by rw [hG1, genFetches_below]; exact foldl_erase_nodup qs _ hnd
  have htg1 : TLabel.tag g ∈ G1.below := by
    rw [hG1, genFetches_below]
    exact foldl_erase_mem qs _ _ htg (fun q _ => by simp)
  rcases vroll_three D P X1 k c hkc with ⟨-, hcD, -⟩ | ⟨r, hkr, hr, hPr, her⟩ | ⟨-, her⟩
  · have := hDs c hcD
    omega
  · left
    rw [her] at hy ⊢
    have hpast : D.length + (P.eraseIdx r).length ≤
        G1.top + (G.pool - 1) + tagOff G (.grp g kind qs) := by
      rw [List.length_eraseIdx_of_lt hr, hDl]
      omega
    obtain ⟨hget, her2⟩ := get_three_past D (P.eraseIdx r) X1 _ hpast
    have hix : G1.top + (G.pool - 1) + tagOff G (.grp g kind qs) - D.length - (P.eraseIdx r).length =
        G1.below.length - 1 - G1.below.idxOf (.tag g) := by
      rw [List.length_eraseIdx_of_lt hr, hDl, ← hoff]; omega
    rw [hget, hix] at hy
    rw [her2, hix]
    obtain ⟨rfl, hX2⟩ := named_read G1.below hnd1 (.tag g) htg1 v R t X1 hX1 y hy
    refine ⟨ws, r, hws, ?_, hr, by rw [hPr, hry], _, hX2, by simp [hDdef]⟩
    rw [← hJ.2, hkr, hDl, hG1t]
  · right
    rw [her] at hy ⊢
    have hpast : D.length + P.length ≤ G1.top + (G.pool - 1) + tagOff G (.grp g kind qs) := by
      rw [hDl]
      omega
    rw [(get_three_past D P _ _ hpast).2]
    exact ⟨D, _, rfl, by rw [hDl], hDs⟩

/-- **A lookup with a copy, honest.** The copy on top reads as `k`; past the copies left, it names
the place `r` of an entry of `P`, which is `HASH160` of the position's opening read by name; or the
roll took an item from under `P`. -/
theorem look_honest (hD : DigestLengthContract E rip) (v : TLabel → Bytes) (R t : List Bytes)
    (G : TGen) (g j p : ℕ) (w : Bytes) (C0 P X : List Bytes) (hC : (w :: C0).length = G.top)
    (hCs : ∀ c ∈ C0, c.length ≤ 4) (hPl : P.length = G.pool)
    (hX : X ++ t = G.below.reverse.map v ++ R) (hnd : G.below.Nodup) (hH : TLabel.gH p ∈ G.below)
    (hb : ∀ s ∈ (genEv G (.look g j p)).1, s.dep < 2 ^ 31) (sep : ℕ) (st' : State)
    (h : irun E A rip (stepsOps (genEv G (.look g j p)).1) ⟨(w :: C0) ++ (P ++ X), sep⟩ = some st') :
    (∃ k r, E.numOf w = some k ∧ k = (G.top - 1) + r ∧ r < P.length ∧
      P[r]? = some (E.hash160 (v (.gH p))) ∧ st' = ⟨C0 ++ (P.eraseIdx r ++ X), sep⟩) ∨
    (∃ C' Y' : List Bytes, st' = ⟨C' ++ (P ++ Y'), sep⟩ ∧
      C'.length = (genEv G (.look g j p)).2.top ∧ ∀ c ∈ C', c.length ≤ 4) := by
  simp only [genEv, stepsOps, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h hb ⊢
  rw [irun_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k, c, hkn, hkc, rfl⟩ := vroll_any E A rip w _ sep st1 (by simpa using h1)
  have hd := hb (.hchk (TGen.depth ⟨G.top, G.pool - 1, G.below⟩ (.gH p))) (by simp)
  simp only [TStep.dep] at hd
  obtain ⟨H, hHr, hHc, rfl⟩ := hchk_any E A rip _ hd c _ sep st' h2
  have hc20 : c.length = 20 := by rw [← hHc]; exact hD.1 H
  simp only [List.length_cons] at hC
  rcases vroll_three C0 P X k c hkc with ⟨-, hcD, -⟩ | ⟨r, hkr, hr, hPr, her⟩ | ⟨-, her⟩
  · have := hCs c hcD
    omega
  · left
    rw [her] at hHr ⊢
    have hidx : TGen.depth ⟨G.top, G.pool - 1, G.below⟩ (.gH p) =
        (C0.length + (P.eraseIdx r).length + (G.below.length - 1 - G.below.idxOf (.gH p))) + 1 := by
      unfold TGen.depth
      rw [List.length_eraseIdx_of_lt hr]
      simp only
      omega
    rw [hidx, List.getElem?_cons_succ, (get_three_past C0 (P.eraseIdx r) X _ (by omega)).1] at hHr
    rw [show C0.length + (P.eraseIdx r).length + (G.below.length - 1 - G.below.idxOf (.gH p)) -
      C0.length - (P.eraseIdx r).length = G.below.length - 1 - G.below.idxOf (.gH p) by omega] at hHr
    obtain ⟨rfl, -⟩ := named_read G.below hnd (.gH p) hH v R t X hX H hHr
    exact ⟨k, r, hkn, by omega, hr, by rw [hPr, hHc], rfl⟩
  · right
    rw [her]
    exact ⟨C0, _, rfl, by omega, hCs⟩

/-- **A lookup with an index of its own, honest.** The index is read by name; past the copies it
names the place `r` of an entry of `P`, which is `HASH160` of the position's opening read by name;
or the roll took an item from under `P`. -/
theorem free_honest (hD : DigestLengthContract E rip) (v : TLabel → Bytes) (R t : List Bytes)
    (G : TGen) (p : ℕ) (C P X : List Bytes) (hC : C.length = G.top) (hCs : ∀ c ∈ C, c.length ≤ 4)
    (hPl : P.length = G.pool) (hX : X ++ t = G.below.reverse.map v ++ R) (hnd : G.below.Nodup)
    (hI : TLabel.idx p ∈ G.below) (hH : TLabel.gH p ∈ G.below)
    (hb : ∀ s ∈ (genEv G (.free p)).1, s.dep < 2 ^ 31) (sep : ℕ) (st' : State)
    (h : irun E A rip (stepsOps (genEv G (.free p)).1) ⟨C ++ (P ++ X), sep⟩ = some st') :
    (∃ k r, E.numOf (v (.idx p)) = some k ∧ k = G.top + r ∧ r < P.length ∧
      P[r]? = some (E.hash160 (v (.gH p))) ∧ ∃ X' : List Bytes,
        X' ++ t = (genEv G (.free p)).2.below.reverse.map v ++ R ∧
        st' = ⟨C ++ (P.eraseIdx r ++ X'), sep⟩) ∨
    (∃ C' Y' : List Bytes, st' = ⟨C' ++ (P ++ Y'), sep⟩ ∧
      C'.length = (genEv G (.free p)).2.top ∧ ∀ c ∈ C', c.length ≤ 4) := by
  simp only [genEv, stepsOps, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h hb ⊢
  rw [irun_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  have hd1 := hb (.fetch (G.depth (.idx p))) (by simp)
  simp only [TStep.dep] at hd1
  obtain ⟨a, ha, rfl⟩ := fetchStep_any E A rip _ hd1 _ sep st1 h1
  have hpast : C.length + P.length ≤ G.depth (.idx p) := by unfold TGen.depth; omega
  obtain ⟨hget, her⟩ := get_three_past C P X _ hpast
  have hoff : G.depth (.idx p) - C.length - P.length = G.below.length - 1 - G.below.idxOf (.idx p) := by
    unfold TGen.depth; omega
  rw [hget, hoff] at ha
  rw [her, hoff] at h2
  obtain ⟨rfl, hX1⟩ := named_read G.below hnd (.idx p) hI v R t X hX a ha
  set X1 := X.eraseIdx (G.below.length - 1 - G.below.idxOf (.idx p)) with hX1def
  rw [irun_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨k, c, hkn, hkc, rfl⟩ := vroll_any E A rip _ _ sep st2 h3
  have hd := hb (.hchk (TGen.depth ⟨G.top + 1, G.pool - 1, G.below.erase (.idx p)⟩ (.gH p)))
    (by simp)
  simp only [TStep.dep] at hd
  obtain ⟨H, hHr, hHc, rfl⟩ := hchk_any E A rip _ hd c _ sep st' h4
  have hc20 : c.length = 20 := by rw [← hHc]; exact hD.1 H
  have hnd1 : (G.below.erase (.idx p)).Nodup := hnd.erase _
  have hH1 : TLabel.gH p ∈ G.below.erase (.idx p) := (List.mem_erase_of_ne (by simp)).mpr hH
  rcases vroll_three C P X1 k c hkc with ⟨-, hcD, -⟩ | ⟨r, hkr, hr, hPr, her2⟩ | ⟨-, her2⟩
  · have := hCs c hcD
    omega
  · left
    rw [her2] at hHr ⊢
    have hidx : TGen.depth ⟨G.top + 1, G.pool - 1, G.below.erase (.idx p)⟩ (.gH p) =
        (C.length + (P.eraseIdx r).length + ((G.below.erase (.idx p)).length - 1 -
          (G.below.erase (.idx p)).idxOf (.gH p))) + 1 := by
      unfold TGen.depth
      rw [List.length_eraseIdx_of_lt hr]
      simp only
      omega
    rw [hidx, List.getElem?_cons_succ, (get_three_past C (P.eraseIdx r) X1 _ (by omega)).1] at hHr
    rw [show C.length + (P.eraseIdx r).length + ((G.below.erase (.idx p)).length - 1 -
      (G.below.erase (.idx p)).idxOf (.gH p)) - C.length - (P.eraseIdx r).length =
      (G.below.erase (.idx p)).length - 1 - (G.below.erase (.idx p)).idxOf (.gH p) by omega] at hHr
    obtain ⟨rfl, -⟩ := named_read _ hnd1 (.gH p) hH1 v R t X1 hX1 H hHr
    exact ⟨k, r, hkn, by omega, hr, by rw [hPr, hHc], X1, hX1, rfl⟩
  · right
    rw [her2]
    exact ⟨C, _, rfl, by simp [hC], hCs⟩

/-- The copies of a stack of positions, by name. -/
def copiesOf (v : TLabel → Bytes) (cs : List ℕ) : List Bytes := cs.map fun q => v (.idx q)

/-- **The events, honest or not.** From an exact count, with the part under the pool a prefix of the
witness by name and the walk's state `S` on the same entries: either every event took an entry of the
pool, and then the walk takes the same steps (`twalkRun` with the openings and the tags read by name)
and keeps its invariant; or the pool is left one entry longer than the count, at least. -/
theorem evs_honest (hA : IntContract E A) (hD : DigestLengthContract E rip) (K : ℕ) (hK1 : 1 ≤ K)
    (v : TLabel → Bytes) (R t : List Bytes) :
    ∀ (evs : List REv) (G : TGen) (cs : List ℕ) (S : TW) (X : List Bytes) (sep : ℕ) (st' : State),
      twf K G evs = true → labOK G cs evs = true → G.below.Nodup → cs.length = G.top →
      (∀ q ∈ cs, ∃ z, A.intOf (v (.idx q)) = some z) → S.left.Nodup → S.left.length = G.pool →
      (∀ x ∈ S.left, x.length = 20) → X ++ t = G.below.reverse.map v ++ R → TInv E A v S →
      evs.length ≤ K →
      irun E A rip (stepsOps (genEvs G evs).1) ⟨copiesOf v cs ++ (S.left ++ X), sep⟩ = some st' →
      (∃ (S' : TW) (X' : List Bytes),
        twalkRun (fun p => E.hash160 (v (.gH p))) (fun g => rip (v (.tag g))) G S evs = some S' ∧
        TInv E A v S' ∧ X' ++ t = (genEvs G evs).2.below.reverse.map v ++ R ∧
        st' = ⟨copiesOf v (cstepEvs cs evs) ++ (S'.left ++ X'), sep⟩) ∨
      (∃ C' P' Y' : List Bytes, st' = ⟨C' ++ (P' ++ Y'), sep⟩ ∧ C'.length = (genEvs G evs).2.top ∧
        P'.Sublist S.left ∧ S.left.length < P'.length + evs.length)
  | [], G, cs, S, X, sep, st', _, _, _, _, _, _, _, _, hX, hinv, _, h => by
    simp only [genEvs, stepsOps, List.flatMap_nil, irun, Option.some.injEq] at h
    exact Or.inl ⟨S, X, rfl, hinv, hX, by simp [cstepEvs, ← h]⟩
  | e :: es, G, cs, S, X, sep, st', hw, hl, hnd, hcs, hcn, hSn, hSl, hS20, hX, hinv, hK, h => by
    simp only [twf, Bool.and_eq_true] at hw
    obtain ⟨he, hw'⟩ := hw
    simp only [labOK, Bool.and_eq_true] at hl
    obtain ⟨hle, hl'⟩ := hl
    simp only [genEvs, List.length_cons] at h hK ⊢
    rw [stepsOps_append, irun_append] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have hCs : ∀ c ∈ copiesOf v cs, c.length ≤ 4 := by
      intro c hc
      simp only [copiesOf, List.mem_map] at hc
      obtain ⟨q, hq, rfl⟩ := hc
      obtain ⟨z, hz⟩ := hcn q hq
      exact hA.short hz
    have hCl : (copiesOf v cs).length = G.top := by simp [copiesOf, hcs]
    have hpool := genEv_pool G e
    have hp1 := evOK_pool he
    -- the dishonest branch: the rest of the events on any stack
    have keep_rest : ∀ C1 Y1 : List Bytes, st1 = ⟨C1 ++ (S.left ++ Y1), sep⟩ →
        C1.length = (genEv G e).2.top → (∀ c ∈ C1, c.length ≤ 4) →
        ∃ C' P' Y' : List Bytes, st' = ⟨C' ++ (P' ++ Y'), sep⟩ ∧
          C'.length = (genEvs (genEv G e).2 es).2.top ∧ P'.Sublist S.left ∧
          S.left.length < P'.length + (es.length + 1) := by
      intro C1 Y1 hst hC1 hC1s
      subst hst
      obtain ⟨C2, P2, Y2, rfl, hC2, hs2, hl2⟩ := evs_keep E A rip hA hD K es (genEv G e).2 C1
        S.left Y1 sep st' hw' hC1 hC1s hS20 (by omega) h2
      exact ⟨C2, P2, Y2, rfl, hC2, hs2, by omega⟩
    cases e with
    | grp g kind qs =>
      simp only [evOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true] at he
      obtain ⟨⟨⟨⟨hk, hq⟩, hoff⟩, -⟩, hb⟩ := he
      simp only [labEv, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hle
      obtain ⟨⟨hqn, hin⟩, htg⟩ := hle
      rcases grp_honest E A rip hA hD v R t G g kind qs (by tauto) hq (copiesOf v cs) S.left X hCl
        hCs hSl hS20 hX hnd hqn hin htg (by omega) hb sep st1 h1 with
        ⟨ws, r, hws, hj, hr, hPr, X1, hX1, rfl⟩ | ⟨C1, Y1, hst, hC1, hC1s⟩
      · -- honest
        have hws' : List.Forall₂ (fun q w => A.intOf (v (.idx q)) = some w) qs ws :=
          (forall2_map_left (fun q => v (.idx q)) qs ws).mp hws
        have hmem : rip (v (.tag g)) ∈ S.left := List.mem_of_getElem? hPr
        have hidx := nodup_idxOf_get hSn hPr
        have herase := nodup_erase_get hSn hPr
        set S1 : TW := ⟨S.left.erase (rip (v (.tag g))), S.w, S.done,
          (kind, qs, S.left.idxOf (rip (v (.tag g))), G.top + qs.length) :: S.grps⟩ with hS1
        have hstep : twalkEv (fun p => E.hash160 (v (.gH p))) (fun g => rip (v (.tag g))) G S
            (.grp g kind qs) = some S1 := by
          simp only [twalkEv, if_pos hmem, hS1]
        have hinv1 : TInv E A v S1 := by
          refine ⟨hinv.1, ?_⟩
          intro x hx
          simp only [hS1, List.mem_cons] at hx
          rcases hx with rfl | hx
          · refine ⟨ws, hws', ?_⟩
            rw [hidx, hj]
          · exact hinv.2 x hx
        have hcs1 : (cstep cs (.grp g kind qs)).length = (genEv G (.grp g kind qs)).2.top := by
          simp [cstep, (genEv_grp_top G g kind qs).1, hcs]; omega
        have hcn1 : ∀ q ∈ cstep cs (.grp g kind qs), ∃ z, A.intOf (v (.idx q)) = some z := by
          intro q hq'
          simp only [cstep, List.mem_append, List.mem_reverse] at hq'
          rcases hq' with hq' | hq'
          · obtain ⟨w, hw⟩ := forall2_left hws' q hq'
            exact ⟨w, hw⟩
          · exact hcn q hq'
        have hnd1 : (genEv G (.grp g kind qs)).2.below.Nodup := by
          show ((genFetches G qs).2.below.erase (.tag g)).Nodup
          rw [genFetches_below]
          exact (foldl_erase_nodup qs _ hnd).erase _
        have hS1l : S1.left = S.left.eraseIdx r := by rw [hS1]; exact herase
        have hst1 : ((qs.map fun q => v (.idx q)).reverse ++ copiesOf v cs) ++ (S.left.eraseIdx r ++ X1) =
            copiesOf v (cstep cs (.grp g kind qs)) ++ (S1.left ++ X1) := by
          rw [hS1l]; simp [copiesOf, cstep, List.map_reverse]
        rw [hst1] at h2
        rcases evs_honest hA hD K hK1 v R t es (genEv G (.grp g kind qs)).2 (cstep cs (.grp g kind qs))
          S1 X1 sep st' hw' hl' hnd1 hcs1 hcn1 (by rw [hS1l]; exact hSn.sublist (List.eraseIdx_sublist _ _))
          (by rw [hS1l, List.length_eraseIdx_of_lt hr, hpool, hSl])
          (by rw [hS1l]; exact fun x hx => hS20 x ((List.eraseIdx_sublist _ _).subset hx))
          hX1 hinv1 (by omega) h2 with ⟨S', X', hrun, hinv', hX', rfl⟩ | ⟨C', P', Y', rfl, hC', hs', hl''⟩
        · left
          refine ⟨S', X', ?_, hinv', hX', by simp [cstepEvs]⟩
          simp only [twalkRun, hstep, Option.bind_some]
          exact hrun
        · right
          refine ⟨C', P', Y', rfl, hC', ?_, ?_⟩
          · rw [hS1l] at hs'; exact hs'.trans (List.eraseIdx_sublist _ _)
          · rw [hS1l, List.length_eraseIdx_of_lt hr] at hl''; omega
      · right
        exact keep_rest C1 Y1 hst hC1 hC1s
    | look g j p =>
      simp only [evOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
      obtain ⟨⟨htop, -⟩, hb⟩ := he
      simp only [labEv, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      obtain ⟨hhd, hH⟩ := hle
      obtain ⟨cs0, rfl⟩ : ∃ cs0, cs = p :: cs0 := by
        cases cs with
        | nil => simp at hhd
        | cons q cs0 => simp at hhd; exact ⟨cs0, by rw [hhd]⟩
      have hstk : copiesOf v (p :: cs0) = v (.idx p) :: copiesOf v cs0 := rfl
      rw [hstk] at h1
      rcases look_honest E A rip hD v R t G g j p (v (.idx p)) (copiesOf v cs0) S.left X
        (by rw [← hstk]; exact hCl) (fun c hc => hCs c (by rw [hstk]; simp [hc])) hSl hX hnd hH hb
        sep st1 h1 with ⟨k, r, hkn, hkr, hr, hPr, rfl⟩ | ⟨C1, Y1, hst, hC1, hC1s⟩
      · have hmem : E.hash160 (v (.gH p)) ∈ S.left := List.mem_of_getElem? hPr
        have hidx := nodup_idxOf_get hSn hPr
        have herase := nodup_erase_get hSn hPr
        set S1 : TW := ⟨S.left.erase (E.hash160 (v (.gH p))),
          Function.update S.w p (S.left.idxOf (E.hash160 (v (.gH p))) + (G.top - 1)), p :: S.done,
          S.grps⟩ with hS1
        have hstep : twalkEv (fun p => E.hash160 (v (.gH p))) (fun g => rip (v (.tag g))) G S
            (.look g j p) = some S1 := by
          simp only [twalkEv, if_pos hmem, hS1]
        have hinv1 : TInv E A v S1 := by
          refine ⟨?_, hinv.2⟩
          intro p' hp'
          simp only [hS1, List.mem_cons] at hp'
          by_cases hpp : p' = p
          · subst hpp
            refine ⟨k, hkn, ?_⟩
            simp only [hS1, Function.update_self, hidx]
            omega
          · rcases hp' with rfl | hp'
            · exact absurd rfl hpp
            · obtain ⟨k', hk', hw'⟩ := hinv.1 p' hp'
              exact ⟨k', hk', by simp only [hS1, Function.update_of_ne hpp]; exact hw'⟩
        have hS1l : S1.left = S.left.eraseIdx r := by rw [hS1]; exact herase
        have hst1 : copiesOf v cs0 ++ (S.left.eraseIdx r ++ X) =
            copiesOf v (cstep (p :: cs0) (.look g j p)) ++ (S1.left ++ X) := by
          rw [hS1l]; rfl
        rw [hst1] at h2
        rcases evs_honest hA hD K hK1 v R t es (genEv G (.look g j p)).2 (cstep (p :: cs0) (.look g j p))
          S1 X sep st' hw' hl' hnd (by simp [cstep, genEv]; simp at hcs; omega)
          (fun q hq => hcn q (by simp [cstep] at hq; simp [hq]))
          (by rw [hS1l]; exact hSn.sublist (List.eraseIdx_sublist _ _))
          (by rw [hS1l, List.length_eraseIdx_of_lt hr, hpool, hSl])
          (by rw [hS1l]; exact fun x hx => hS20 x ((List.eraseIdx_sublist _ _).subset hx))
          hX hinv1 (by omega) h2 with ⟨S', X', hrun, hinv', hX', rfl⟩ | ⟨C', P', Y', rfl, hC', hs', hl''⟩
        · left
          refine ⟨S', X', ?_, hinv', hX', by simp [cstepEvs]⟩
          simp only [twalkRun, hstep, Option.bind_some]
          exact hrun
        · right
          refine ⟨C', P', Y', rfl, hC', ?_, ?_⟩
          · rw [hS1l] at hs'; exact hs'.trans (List.eraseIdx_sublist _ _)
          · rw [hS1l, List.length_eraseIdx_of_lt hr] at hl''; omega
      · right
        exact keep_rest C1 Y1 hst hC1 hC1s
    | free p =>
      simp only [evOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
      obtain ⟨-, hb⟩ := he
      simp only [labEv, Bool.and_eq_true, decide_eq_true_eq] at hle
      obtain ⟨hI, hH⟩ := hle
      rcases free_honest E A rip hD v R t G p (copiesOf v cs) S.left X hCl hCs hSl hX hnd hI hH hb
        sep st1 h1 with ⟨k, r, hkn, hkr, hr, hPr, X1, hX1, rfl⟩ | ⟨C1, Y1, hst, hC1, hC1s⟩
      · have hmem : E.hash160 (v (.gH p)) ∈ S.left := List.mem_of_getElem? hPr
        have hidx := nodup_idxOf_get hSn hPr
        have herase := nodup_erase_get hSn hPr
        set S1 : TW := ⟨S.left.erase (E.hash160 (v (.gH p))),
          Function.update S.w p (S.left.idxOf (E.hash160 (v (.gH p))) + G.top), p :: S.done,
          S.grps⟩ with hS1
        have hstep : twalkEv (fun p => E.hash160 (v (.gH p))) (fun g => rip (v (.tag g))) G S
            (.free p) = some S1 := by
          simp only [twalkEv, if_pos hmem, hS1]
        have hinv1 : TInv E A v S1 := by
          refine ⟨?_, hinv.2⟩
          intro p' hp'
          simp only [hS1, List.mem_cons] at hp'
          by_cases hpp : p' = p
          · subst hpp
            refine ⟨k, hkn, ?_⟩
            simp only [hS1, Function.update_self, hidx]
            omega
          · rcases hp' with rfl | hp'
            · exact absurd rfl hpp
            · obtain ⟨k', hk', hw'⟩ := hinv.1 p' hp'
              exact ⟨k', hk', by simp only [hS1, Function.update_of_ne hpp]; exact hw'⟩
        have hS1l : S1.left = S.left.eraseIdx r := by rw [hS1]; exact herase
        have hst1 : copiesOf v cs ++ (S.left.eraseIdx r ++ X1) =
            copiesOf v (cstep cs (.free p)) ++ (S1.left ++ X1) := by
          rw [hS1l]; rfl
        rw [hst1] at h2
        rcases evs_honest hA hD K hK1 v R t es (genEv G (.free p)).2 (cstep cs (.free p))
          S1 X1 sep st' hw' hl' (hnd.erase _) (by simp [cstep, genEv, hcs]) (fun q hq => hcn q hq)
          (by rw [hS1l]; exact hSn.sublist (List.eraseIdx_sublist _ _))
          (by rw [hS1l, List.length_eraseIdx_of_lt hr, hpool, hSl])
          (by rw [hS1l]; exact fun x hx => hS20 x ((List.eraseIdx_sublist _ _).subset hx))
          hX1 hinv1 (by omega) h2 with ⟨S', X', hrun, hinv', hX', rfl⟩ | ⟨C', P', Y', rfl, hC', hs', hl''⟩
        · left
          refine ⟨S', X', ?_, hinv', hX', by simp [cstepEvs]⟩
          simp only [twalkRun, hstep, Option.bind_some]
          exact hrun
        · right
          refine ⟨C', P', Y', rfl, hC', ?_, ?_⟩
          · rw [hS1l] at hs'; exact hs'.trans (List.eraseIdx_sublist _ _)
          · rw [hS1l, List.length_eraseIdx_of_lt hr] at hl''; omega
      · right
        exact keep_rest C1 Y1 hst hC1 hC1s

end keep

/-! ### Counts of the program and of the walk -/

theorem twf_length (K : ℕ) : ∀ (evs : List REv) (G : TGen), twf K G evs = true → evs.length ≤ G.pool
  | [], G, _ => by simp
  | e :: es, G, h => by
    simp only [twf, Bool.and_eq_true] at h
    have h1 := evOK_pool h.1
    have h2 := twf_length K es _ h.2
    rw [genEv_pool] at h2
    simp only [List.length_cons]
    omega

theorem genEvs_pool : ∀ (evs : List REv) (G : TGen), (genEvs G evs).2.pool = G.pool - evs.length
  | [], G => by simp [genEvs]
  | e :: es, G => by
    simp only [genEvs, List.length_cons]
    rw [genEvs_pool es, genEv_pool]
    omega

theorem cstepEvs_length : ∀ (evs : List REv) (G : TGen) (cs : List ℕ), labOK G cs evs = true →
    cs.length = G.top → (cstepEvs cs evs).length = (genEvs G evs).2.top
  | [], G, cs, _, h => by simp [cstepEvs, genEvs, h]
  | e :: es, G, cs, hl, h => by
    simp only [labOK, Bool.and_eq_true] at hl
    simp only [cstepEvs, genEvs]
    refine cstepEvs_length es _ _ hl.2 ?_
    cases e with
    | grp g kind qs => simp [cstep, (genEv_grp_top G g kind qs).1, h]; omega
    | look g j p =>
      simp only [labEv, Bool.and_eq_true, beq_iff_eq] at hl
      cases cs with
      | nil => simp at hl
      | cons q cs0 => simp only [cstep, List.tail_cons, genEv]; simp at h; omega
    | free p => simp [cstep, genEv, h]

/-- The positions looked up by the events, in order. -/
def donePos : List REv → List ℕ
  | [] => []
  | .look _ _ p :: es => p :: donePos es
  | .free p :: es => p :: donePos es
  | .grp _ _ _ :: es => donePos es

/-- Every copy's position is looked up. -/
def allLooked (evs : List REv) : Bool :=
  evs.all fun e => match e with
    | .grp _ _ qs => qs.all fun q => decide (q ∈ donePos evs)
    | _ => true

section walkcount

variable (byPos tagE : ℕ → Bytes)

theorem twalkRun_left : ∀ (evs : List REv) (G : TGen) (S S' : TW),
    twalkRun byPos tagE G S evs = some S' → S'.left.length + evs.length = S.left.length
  | [], G, S, S', h => by simp only [twalkRun, Option.some.injEq] at h; subst h; simp
  | e :: es, G, S, S', h => by
    simp only [twalkRun] at h
    obtain ⟨S1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have := twalkRun_left es _ S1 S' h2
    have hl : S1.left.length + 1 = S.left.length := by
      cases e with
      | grp g kind qs =>
        simp only [twalkEv] at h1
        split_ifs at h1 with hm
        obtain rfl := Option.some.inj h1
        simp [List.length_erase_of_mem hm]
        have := List.length_pos_of_mem hm
        omega
      | look g j p =>
        simp only [twalkEv] at h1
        split_ifs at h1 with hm
        obtain rfl := Option.some.inj h1
        simp [List.length_erase_of_mem hm]
        have := List.length_pos_of_mem hm
        omega
      | free p =>
        simp only [twalkEv] at h1
        split_ifs at h1 with hm
        obtain rfl := Option.some.inj h1
        simp [List.length_erase_of_mem hm]
        have := List.length_pos_of_mem hm
        omega
    simp only [List.length_cons]
    omega

theorem twalkRun_done : ∀ (evs : List REv) (G : TGen) (S S' : TW),
    twalkRun byPos tagE G S evs = some S' →
      (∀ p ∈ S.done, p ∈ S'.done) ∧ (∀ p ∈ donePos evs, p ∈ S'.done)
  | [], G, S, S', h => by
    simp only [twalkRun, Option.some.injEq] at h; subst h; simp [donePos]
  | e :: es, G, S, S', h => by
    simp only [twalkRun] at h
    obtain ⟨S1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ih1, ih2⟩ := twalkRun_done es _ S1 S' h2
    cases e with
    | grp g kind qs =>
      simp only [twalkEv] at h1
      split_ifs at h1 with hm
      obtain rfl := Option.some.inj h1
      exact ⟨ih1, fun p hp => ih2 p (by simpa [donePos] using hp)⟩
    | look g j p =>
      simp only [twalkEv] at h1
      split_ifs at h1 with hm
      obtain rfl := Option.some.inj h1
      refine ⟨fun q hq => ih1 q (by simp [hq]), fun q hq => ?_⟩
      simp only [donePos, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ih1 _ (by simp)
      · exact ih2 q hq
    | free p =>
      simp only [twalkEv] at h1
      split_ifs at h1 with hm
      obtain rfl := Option.some.inj h1
      refine ⟨fun q hq => ih1 q (by simp [hq]), fun q hq => ?_⟩
      simp only [donePos, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ih1 _ (by simp)
      · exact ih2 q hq

theorem twalkRun_grps : ∀ (evs : List REv) (G : TGen) (S S' : TW),
    twalkRun byPos tagE G S evs = some S' →
      ∀ x ∈ S'.grps, x ∈ S.grps ∨ ∃ g, REv.grp g x.1 x.2.1 ∈ evs
  | [], G, S, S', h => by
    simp only [twalkRun, Option.some.injEq] at h; subst h; exact fun x hx => Or.inl hx
  | e :: es, G, S, S', h => by
    simp only [twalkRun] at h
    obtain ⟨S1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    intro x hx
    rcases twalkRun_grps es _ S1 S' h2 x hx with hx1 | ⟨g, hg⟩
    · cases e with
      | grp g kind qs =>
        simp only [twalkEv] at h1
        split_ifs at h1 with hm
        obtain rfl := Option.some.inj h1
        simp only [List.mem_cons] at hx1
        rcases hx1 with rfl | hx1
        · exact Or.inr ⟨g, by simp⟩
        · exact Or.inl hx1
      | look g j p =>
        simp only [twalkEv] at h1
        split_ifs at h1 with hm
        obtain rfl := Option.some.inj h1
        exact Or.inl hx1
      | free p =>
        simp only [twalkEv] at h1
        split_ifs at h1 with hm
        obtain rfl := Option.some.inj h1
        exact Or.inl hx1
    · exact Or.inr ⟨g, by simp [hg]⟩

end walkcount

/-- A witness is a prefix of itself laid out by name, the item named `a` taken from its place. -/
theorem layout_prefix (l : List TLabel) (hl : l.Nodup) (w : List Bytes) :
    w <+: l.reverse.map (fun a => w.getD (l.length - 1 - l.idxOf a) []) ++ w.drop l.length := by
  rw [List.prefix_iff_getElem?]
  intro i hi
  by_cases hil : i < l.length
  · rw [List.getElem?_append_left (by simpa using hil), List.getElem?_map,
      List.getElem?_reverse hil]
    have hj : l.length - 1 - i < l.length := by omega
    rw [List.getElem?_eq_getElem hj]
    simp only [Option.map_some, Option.some.injEq]
    rw [List.idxOf_getElem hl _ hj, show l.length - 1 - (l.length - 1 - i) = i by omega]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.length_reverse, List.getElem?_drop]
    rw [show l.length + (i - l.length) = i by omega, List.getElem?_eq_getElem hi]

/-! ### Claim 1: the lock from any witness -/

/-- The lock with tags over groups: its pool in the order in which the script pushes it, the number
of groups, the events of its schedule, its gates and the fresh key. -/
structure TLock where
  pool : List Bytes
  ngroups : ℕ
  evs : List REv
  gates : List PGate
  fresh : Bytes

namespace TLock

/-- The count at the start: no copy, the whole pool, every witness item under the pool. -/
def G0 (L : TLock) : TGen := ⟨0, L.pool.length, below0 L.ngroups L.gates.length⟩

def gen (L : TLock) : List TStep × TGen := genEvs L.G0 L.evs

/-- The pushes, the picks and the drops of the commitments left. -/
def prefixOps (L : TLock) : List IOp :=
  L.pool.map (fun c => IOp.base (.push c)) ++
    (stepsOps L.gen.1 ++ (dropOps L.gen.2.pool).map IOp.base)

/-- The gates and the end, as in `NoClamp.lean` and `Pins.lean`. -/
def rest (L : TLock) : Prog :=
  pgatesProg L.gates ++ opsProg ((tailOps Pad.none L.fresh).map XOp.base)

def prefixBytes (L : TLock) : Bytes := L.prefixOps.flatMap IOp.bytes

def gatesOff (L : TLock) : ℕ := L.prefixBytes.length

def bytes (L : TLock) : Bytes := L.prefixBytes ++ L.rest.bytes

/-- **What the theorems ask of a lock**, as a value the kernel computes for an instance: every
event as `evOK` asks with every tag at least as many places under the pool as there are events; the
names as `labOK` asks; the items under the pool all different; no copy left and the gates' items
alone under the pool at the end; every copy's position looked up; some event and some gate; and
the gates' lengths below `2^31`. -/
def ok (L : TLock) : Bool :=
  twf L.evs.length L.G0 L.evs && labOK L.G0 [] L.evs &&
    decide (below0 L.ngroups L.gates.length).Nodup && L.gen.2.top == 0 &&
    decide (L.gen.2.below = belowEnd L.gates.length) && allLooked L.evs &&
    1 ≤ L.evs.length && !L.gates.isEmpty && L.gates.all (fun g => decide (g.cap < 2 ^ 31))

end TLock

/-- The lock accepts a witness: the picks run, then the gates and the end, and exactly one true
item is left. -/
def TLockAccepts (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes) (L : TLock) (w : List Bytes) :
    Prop :=
  ∃ s1, irun E A rip L.prefixOps ⟨w, 0⟩ = some s1 ∧
    ∃ x alt sep, xrun E L.rest L.gatesOff ⟨s1.stack, [], s1.sep⟩ = some ⟨[x], alt, sep⟩ ∧
      E.truthy x = true

theorem flat_length (rs : List PRead) : (flat rs).length = 4 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [flat] at ih ⊢; omega

theorem belowEnd_length (h : ℕ) : ((belowEnd h).reverse.map (fun _ => ([] : Bytes))).length = 4 * h := by
  simp only [List.length_map, List.length_reverse, belowEnd, List.length_flatMap]
  simp [Nat.mul_comm]

/-- **Claim 1: the lock with tags over groups, from any witness.** Under contracts 4, 5, 7 and 8,
with the pool's commitments of 20 bytes, none a key, all different. If the lock accepts a witness,
then:

* the witness is, by name, each group's tag, each gate's items `T A H B` and each position's index,
  laid out as `ilock.script_of` lays them out, and one last item;
* the walk of `ilock.run` (`twalkRun`) takes every event with the entries read by name, the opening
  of position `p` giving `HASH160` of it and the tag of group `g` giving `RIPEMD160` of it: each
  is an entry of the pool, taken once, so the `h + G` entries taken are different entries of the
  pool, and no pick took an item from below the pool;
* every join holds (`twalkJoins`): the indexes of a group, read as numbers, join to the place of
  its tag's entry past the copies above the pool;
* every gate's conditions hold on its items, and the last item verifies under the fresh key.

A join that is negative is no depth: the roll ends the run (`grp_honest`). A join past the pool
takes a witness item: then the pool keeps one more commitment than the drops remove, and the first
gate ends the run (the second branch of `evs_honest`, then `nfirst_gate_fails`). -/
theorem tlock_sound (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes) (hA : IntContract E A)
    (hD : DigestLengthContract E rip) (L : TLock) (hL : L.ok = true)
    (h20 : ∀ c ∈ L.pool, c.length = 20) (hkey : ∀ c ∈ L.pool, E.parseKey c = none)
    (hnd : L.pool.Nodup) (w : List Bytes) (hacc : TLockAccepts E A rip L w) :
    ∃ (v : TLabel → Bytes) (last : Bytes) (S : TW) (rs : List PRead) (sepEnd : ℕ),
      w = (below0 L.ngroups L.gates.length).reverse.map v ++ [last] ∧
      twalkRun (fun p => E.hash160 (v (.gH p))) (fun g => rip (v (.tag g))) L.G0
        ⟨L.pool.reverse, fun _ => 0, [], []⟩ L.evs = some S ∧
      twalkJoins S = true ∧
      flat rs = (belowEnd L.gates.length).reverse.map v ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh := by
  simp only [TLock.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at hL
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨htwf, hlab⟩, hb0⟩, htop⟩, hbend⟩, hlooked⟩, hev1⟩, hgne⟩, hcaps⟩ := hL
  obtain ⟨s1, hs1, x, alt, sep, hrun, hx⟩ := hacc
  unfold TLock.prefixOps at hs1
  rw [irun_append] at hs1
  have hpush : L.pool.map (fun c => IOp.base (.push c)) = (L.pool.map Op.push).map IOp.base := by
    simp
  rw [hpush, irun_base, run_pushes, Option.bind_some, irun_append] at hs1
  obtain ⟨s2, hp, hd⟩ := Option.bind_eq_some_iff.mp hs1
  rw [irun_base] at hd
  obtain ⟨t, ht⟩ := layout_prefix _ hb0 w
  set m := (below0 L.ngroups L.gates.length).length with hm
  set v : TLabel → Bytes := fun a =>
    w.getD (m - 1 - (below0 L.ngroups L.gates.length).idxOf a) [] with hv
  set R := w.drop m with hR
  have hpoolrev : L.pool.reverse ++ w = copiesOf v [] ++ (L.pool.reverse ++ w) := by simp [copiesOf]
  rw [hpoolrev] at hp
  have hcnt := genEvs_pool L.evs L.G0
  have hgend : L.gen = genEvs L.G0 L.evs := rfl
  rcases evs_honest E A rip hA hD L.evs.length hev1 v R t L.evs L.G0 [] ⟨L.pool.reverse, fun _ => 0, [], []⟩
      w 0 s2 htwf hlab hb0 rfl (by simp) (List.nodup_reverse.mpr hnd) (by simp [TLock.G0])
      (fun c hc => h20 c (List.mem_reverse.mp hc)) ht ⟨by simp, by simp⟩ le_rfl hp with
    ⟨S, X', hwalk, hinv, hX', rfl⟩ | ⟨C', P', Y', rfl, hC', hs', hl'⟩
  · -- every event took an entry of the pool
    have hcs0 : cstepEvs [] L.evs = [] := by
      have := cstepEvs_length L.evs L.G0 [] hlab rfl
      rw [← hgend, htop] at this
      exact List.length_eq_zero_iff.mp this
    have hleft : S.left.length = L.gen.2.pool := by
      have := twalkRun_left _ _ L.evs L.G0 _ S hwalk
      rw [hgend, hcnt]
      simp [TLock.G0] at this ⊢
      omega
    rw [hcs0] at hd
    simp only [copiesOf, List.map_nil, List.nil_append] at hd
    rw [← hleft, run_dropOps] at hd
    obtain rfl := Option.some.inj hd
    unfold TLock.rest at hrun
    rw [xrun_append] at hrun
    obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨rs, rest, hstack, hgates, hst2⟩ := pgates_sound E L.gates _ _ st2 hcaps h3
    rw [xrun_opsProg, xrunOps_base] at h4
    obtain ⟨s5, hs5, h5⟩ := Option.map_eq_some_iff.mp h4
    obtain ⟨s5stack, s5sep⟩ := s5
    simp only [XState.mk.injEq] at h5
    obtain ⟨rfl, -, rfl⟩ := h5
    obtain ⟨last, hlast, hcheck⟩ := tail_from_any E Pad.none L.fresh st2.stack st2.sep x _ hs5 hx
    have hrest : rest = [last] := by
      rw [hst2] at hlast
      exact hlast
    subst hrest
    simp only at hstack
    rw [← hgend, hbend] at hX'
    -- the gates' items are the witness by name
    have hlen : (flat rs).length = ((belowEnd L.gates.length).reverse.map v).length := by
      rw [flat_length, hgates.length]
      have := belowEnd_length L.gates.length
      simp only [List.length_map, List.length_reverse] at this ⊢
      omega
    rw [hstack] at hX'
    have hX'' : flat rs ++ ([last] ++ t) = (belowEnd L.gates.length).reverse.map v ++ R := by
      simpa using hX'
    obtain ⟨hfl, hRl⟩ := List.append_inj hX'' hlen
    -- the tail `t` is empty, and the witness ends with the last item
    have ht0 : t = [] := by
      by_contra hne
      have hshort : w.length < m := by
        have := congrArg List.length ht
        simp [hR] at this
        have : 0 < t.length := List.length_pos_of_ne_nil hne
        omega
      have : R = [] := by rw [hR]; exact List.drop_eq_nil_of_le (by omega)
      rw [this] at hRl
      simp at hRl
    subst ht0
    have hw : w = (below0 L.ngroups L.gates.length).reverse.map v ++ [last] := by
      rw [List.append_nil] at ht
      rw [ht, ← hRl]
      simp
    refine ⟨v, last, S, rs, st2.sep, hw, hwalk, ?_, hfl, hgates, hcheck⟩
    refine twalkJoins_of_inv E A hA v S hinv ?_
    intro y hy q hq
    rcases twalkRun_grps _ _ L.evs L.G0 _ S hwalk y hy with hy0 | ⟨g, hg⟩
    · simp at hy0
    · simp only [allLooked, List.all_eq_true] at hlooked
      have := hlooked _ hg
      simp only [List.all_eq_true, decide_eq_true_eq] at this
      exact (twalkRun_done _ _ L.evs L.G0 _ S hwalk).2 q (this q hq)
  · -- some event took an item from under the pool: a commitment is on top after the drops
    exfalso
    have hC0 : C' = [] := by
      rw [← hgend, htop] at hC'
      exact List.length_eq_zero_iff.mp hC'
    subst hC0
    simp only [List.nil_append] at hd
    have hPle : P'.length ≤ L.pool.length := by simpa using hs'.length_le
    obtain ⟨g0, gs, hgs⟩ : ∃ g0 gs, L.gates = g0 :: gs := by
      cases h : L.gates with
      | nil => exact absurd h hgne
      | cons g0 gs => exact ⟨g0, gs, rfl⟩
    have hG0 : L.G0.pool = L.pool.length := rfl
    set q := L.gen.2.pool with hq
    have hqv : q = L.pool.length - L.evs.length := by rw [hq, hgend, hcnt]; rfl
    have hP'gt : q < P'.length := by
      have h1 : L.pool.length < P'.length + L.evs.length := by simpa using hl'
      have h2 := twf_length _ _ _ htwf
      rw [hG0] at h2
      omega
    obtain ⟨C, P2, hCd⟩ : ∃ C P2, P'.drop q = C :: P2 := by
      cases h : P'.drop q with
      | nil =>
        have := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at this
        omega
      | cons C P2 => exact ⟨C, P2, rfl⟩
    have hCmem : C ∈ L.pool := by
      have : C ∈ P' := List.mem_of_mem_drop (by rw [hCd]; simp)
      exact List.mem_reverse.mp (hs'.subset this)
    have hl : (P'.take q).length = q := by
      rw [List.length_take]
      omega
    have hsplit : P' ++ Y' = P'.take q ++ (C :: (P2 ++ Y')) := by
      rw [← List.cons_append, ← hCd, ← List.append_assoc, List.take_append_drop]
    have hdrop := run_dropOps E (P'.take q) (C :: (P2 ++ Y')) 0
    rw [hl, ← hsplit] at hdrop
    rw [hdrop] at hd
    obtain rfl := Option.some.inj hd
    unfold TLock.rest at hrun
    rw [xrun_append] at hrun
    rw [nfirst_gate_fails E L.gates (by rw [hgs]; simp) hcaps C (hkey C hCmem)] at hrun
    exact absurd hrun (by simp)

end Gate
