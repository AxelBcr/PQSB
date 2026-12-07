/-
The pool of openings with an order: what its count of the stack holds.

`gate_choice_research.PoolLock` (the note `gate-private-choices.md`, §7i) puts every family of
openings into the script once, each behind an `OP_IF`, in increasing order. The witness gives a
flag for each family. The flags go to the alt stack, each family's block takes its flag back and
pushes its hashes when the flag is true, and a count of the stack is meant to ask that as many
families were pushed as there are pooled gates.

* `famBlocks_from_any`: the blocks push the hashes of the families whose flag is true, in the
  order of the script. `chosen_sublist`: those families are a sublist of the script's, so they
  are in increasing order, whatever the witness holds.
* `poolBuilt_from_any`: the script as built, with the count behind the blocks. The count holds
  the sum: the items that the witness brought, and the hashes that were pushed. It does not hold
  the number of families. A witness with a flag less and as many items more as a family has
  hashes passes it, and its own items stand where the hashes of a family would.
  `gate-proof/check/pool_count_check.py` shows that on an unmodified Bitcoin Core.
* `poolSelect_from_any`: with the count in front of the blocks, the items of the witness are
  counted before any family is pushed. `pool_exact_families`: if the stack behind the blocks then
  has that many items and `P` families of hashes, exactly `P` families were pushed.

Not modelled: the membership tests behind the count, which reach to the bottom of the stack with
depths that depend on the whole layout, and the pooled gates, whose checks stand in another
order. So `pool_exact_families` takes the size of the stack behind the blocks as given. In the
script it follows from the rest: every later instruction takes a fixed number of items and one
item has to be left.
-/
import GateProof.XGate

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-- The blocks of the families: for each, `OP_FROMALTSTACK OP_IF <its hashes> OP_ENDIF`. -/
def famBlocks : List (List Bytes) → Prog
  | [] => .done
  | hs :: rest => .op .fromAlt (.when (bankCode hs) (famBlocks rest))

/-- The families whose flag is true, in the order of the script. The first flag is the first
family's. -/
noncomputable def chosen (E : Env n Ty) : List (List Bytes) → List Bytes → List (List Bytes)
  | hs :: fams, f :: flags =>
    if E.truthy f then hs :: chosen E fams flags else chosen E fams flags
  | _, _ => []

omit [Fact n.Prime] in
/-- **The order.** The families that were pushed are a sublist of the families of the script. -/
theorem chosen_sublist (E : Env n Ty) :
    ∀ (fams : List (List Bytes)) (flags : List Bytes), (chosen E fams flags).Sublist fams
  | [], _ => by simp [chosen]
  | _ :: _, [] => by simp [chosen]
  | hs :: fams, f :: flags => by
    simp only [chosen]
    split_ifs
    · exact (chosen_sublist E fams flags).cons₂ hs
    · exact (chosen_sublist E fams flags).cons hs

omit [Fact n.Prime] in
theorem chosen_flatten_length (E : Env n Ty) (m : ℕ) :
    ∀ (fams : List (List Bytes)) (flags : List Bytes), (∀ hs ∈ fams, hs.length = m) →
      ((chosen E fams flags).flatten).length = m * (chosen E fams flags).length
  | [], _, _ => by simp [chosen]
  | _ :: _, [], _ => by simp [chosen]
  | hs :: fams, f :: flags, h => by
    have ih := chosen_flatten_length E m fams flags (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [chosen]
    split_ifs
    · simp only [List.flatten_cons, List.length_append, List.length_cons, ih,
        h hs List.mem_cons_self]
      ring
    · exact ih

/-- **The blocks, from any stack.** If the blocks run to the end, the alt stack held a flag for
each family, and the stack has gained the hashes of the families whose flag is true, a later
family above an earlier one. -/
theorem famBlocks_from_any (E : Env n Ty) :
    ∀ (fams : List (List Bytes)) (off : ℕ) (s alt : List Bytes) (sep : ℕ) (st' : XState),
      xrun E (famBlocks fams) off ⟨s, alt, sep⟩ = some st' →
      ∃ flags rest, alt = flags ++ rest ∧ flags.length = fams.length ∧
        st' = ⟨((chosen E fams flags).flatten).reverse ++ s, rest, sep⟩
  | [], off, s, alt, sep, st', h => by
    simp only [famBlocks, xrun, Option.some.injEq] at h
    subst h
    exact ⟨[], alt, rfl, rfl, by simp [chosen]⟩
  | hs :: fams, off, s, alt, sep, st', h => by
    cases alt with
    | nil => simp [famBlocks, xrun, xstep] at h
    | cons f alt' =>
      simp only [famBlocks, xrun, xstep, Option.bind_some] at h
      by_cases hf : E.truthy f
      · simp only [hf, if_true, run_bankCode, Option.bind_some] at h
        obtain ⟨flags, rest, rfl, hlen, rfl⟩ := famBlocks_from_any E fams _ _ _ _ st' h
        exact ⟨f :: flags, rest, rfl, by simp [hlen], by simp [chosen, hf]⟩
      · simp only [hf, Bool.false_eq_true, if_false, Option.bind_some] at h
        obtain ⟨flags, rest, rfl, hlen, rfl⟩ := famBlocks_from_any E fams _ _ _ _ st' h
        exact ⟨f :: flags, rest, rfl, by simp [hlen], by simp [chosen, hf]⟩

theorem toAlts_from_any (E : Env n Ty) :
    ∀ (k : ℕ) (s alt : List Bytes) (sep : ℕ) (st' : XState),
      xrunOps E (List.replicate k XOp.toAlt) ⟨s, alt, sep⟩ = some st' →
      ∃ xs rest, s = xs ++ rest ∧ xs.length = k ∧ st' = ⟨rest, xs.reverse ++ alt, sep⟩
  | 0, s, alt, sep, st', h => by
    simp only [List.replicate_zero, xrunOps, Option.some.injEq] at h
    subst h
    exact ⟨[], s, rfl, rfl, rfl⟩
  | k + 1, s, alt, sep, st', h => by
    cases s with
    | nil => simp [List.replicate_succ, xrunOps, xstep] at h
    | cons x s' =>
      simp only [List.replicate_succ, xrunOps, xstep, Option.bind_some] at h
      obtain ⟨xs, rest, rfl, hlen, rfl⟩ := toAlts_from_any E k s' (x :: alt) sep st' h
      exact ⟨x :: xs, rest, rfl, by simp [hlen], by simp⟩

/-- `OP_DEPTH <d> OP_EQUALVERIFY`. -/
def countOps (d : ℕ) : List XOp := [XOp.depth, XOp.base (Op.num d), XOp.base Op.equalVerify]

/-- **The count, from any stack.** It runs exactly when the stack has `d` items, and leaves it. -/
theorem count_from_any (E : Env n Ty) (d : ℕ) (hd : d < 2 ^ 31) (s alt : List Bytes) (sep : ℕ)
    (st' : XState) (h : xrunOps E (countOps d) ⟨s, alt, sep⟩ = some st') :
    s.length = d ∧ st' = ⟨s, alt, sep⟩ := by
  by_cases hs : s.length < 2 ^ 31
  · have h1 : xrunOps E (countOps d) ⟨s, alt, sep⟩ =
        if E.ofNum s.length = E.ofNum d then some ⟨s, alt, sep⟩ else none := by
      simp only [countOps, xrunOps, xstep, stepOp, if_pos hs, Option.bind_some, Option.map_some]
      split_ifs <;> rfl
    rw [h1] at h
    split_ifs at h with he
    have h2 := congrArg E.numOf he
    rw [E.numOf_ofNum _ hs, E.numOf_ofNum _ hd] at h2
    exact ⟨Option.some.inj h2, (Option.some.inj h).symm⟩
  · have h1 : xrunOps E (countOps d) ⟨s, alt, sep⟩ = none := by
      simp only [countOps, xrunOps, xstep, if_neg hs, Option.bind_none]
    rw [h1] at h
    exact absurd h (by simp)

/-- The script as built: the flags to the alt stack, the blocks, and then the count. -/
def poolBuilt (fams : List (List Bytes)) (d : ℕ) : Prog :=
  opsProg (List.replicate fams.length XOp.toAlt) ++ (famBlocks fams ++ opsProg (countOps d))

/-- The count in front of the blocks. -/
def poolSelect (fams : List (List Bytes)) (d0 : ℕ) : Prog :=
  opsProg (List.replicate fams.length XOp.toAlt ++ countOps d0) ++ famBlocks fams

/-- **The script as built holds the sum, not the number of families.** If it runs to the end,
the witness's stack was a flag for each family and a rest, and the items of the rest and the
hashes that were pushed are `d` together. Nothing else is asked: any number of families `j` with
a rest of `d - m j` items passes. -/
theorem poolBuilt_from_any (E : Env n Ty) (fams : List (List Bytes)) (m d : ℕ) (hd : d < 2 ^ 31)
    (hU : ∀ hs ∈ fams, hs.length = m) (off : ℕ) (s alt : List Bytes) (sep : ℕ) (st' : XState)
    (h : xrun E (poolBuilt fams d) off ⟨s, alt, sep⟩ = some st') :
    ∃ flags rest, s = flags ++ rest ∧ flags.length = fams.length ∧
      rest.length + m * (chosen E fams flags.reverse).length = d ∧
      st' = ⟨((chosen E fams flags.reverse).flatten).reverse ++ rest, alt, sep⟩ := by
  unfold poolBuilt at h
  rw [xrun_append, xrun_opsProg] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨xs, rest, rfl, hxs, rfl⟩ := toAlts_from_any E _ s alt sep st1 h1
  rw [xrun_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨flags, ralt, halt, hfl, rfl⟩ := famBlocks_from_any E fams _ _ _ _ st2 h3
  obtain ⟨rfl, rfl⟩ := List.append_inj halt (by simp [hxs, hfl])
  rw [xrun_opsProg] at h4
  obtain ⟨hlen, rfl⟩ := count_from_any E d hd _ _ _ st' h4
  refine ⟨xs, rest, rfl, hxs, ?_, rfl⟩
  rw [← hlen, List.length_append, List.length_reverse, chosen_flatten_length E m fams _ hU]
  ring

/-- **The count in front, from any stack.** If it runs to the end, the witness's stack was a flag
for each family and a rest of exactly `d0` items, and the stack is then the hashes of the
families whose flag is true, on that rest. -/
theorem poolSelect_from_any (E : Env n Ty) (fams : List (List Bytes)) (d0 : ℕ) (hd : d0 < 2 ^ 31)
    (off : ℕ) (s alt : List Bytes) (sep : ℕ) (st' : XState)
    (h : xrun E (poolSelect fams d0) off ⟨s, alt, sep⟩ = some st') :
    ∃ flags rest, s = flags ++ rest ∧ flags.length = fams.length ∧ rest.length = d0 ∧
      st' = ⟨((chosen E fams flags.reverse).flatten).reverse ++ rest, alt, sep⟩ := by
  unfold poolSelect at h
  rw [xrun_append, xrun_opsProg, xrunOps_append] at h
  obtain ⟨st2, h12, h3⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h12
  obtain ⟨xs, rest, rfl, hxs, rfl⟩ := toAlts_from_any E _ s alt sep st1 h1
  obtain ⟨hlen, rfl⟩ := count_from_any E d0 hd _ _ _ st2 h2
  obtain ⟨flags, ralt, halt, hfl, rfl⟩ := famBlocks_from_any E fams _ _ _ _ st' h3
  obtain ⟨rfl, rfl⟩ := List.append_inj halt (by simp [hxs, hfl])
  exact ⟨xs, rest, rfl, hxs, hlen, rfl⟩

/-- **Exactly `P` families, in increasing order.** With the count in front: if the stack behind
the blocks has `d0 + m P` items, where every family has `m ≥ 1` hashes, then exactly `P` families
were pushed, and they are a sublist of the families of the script. -/
theorem pool_exact_families (E : Env n Ty) (fams : List (List Bytes)) (m d0 P : ℕ) (hm : 1 ≤ m)
    (hd : d0 < 2 ^ 31) (hU : ∀ hs ∈ fams, hs.length = m) (off : ℕ) (s alt : List Bytes) (sep : ℕ)
    (st' : XState) (h : xrun E (poolSelect fams d0) off ⟨s, alt, sep⟩ = some st')
    (hlen : st'.stack.length = d0 + m * P) :
    ∃ (flags rest : List Bytes) (sel : List (List Bytes)), s = flags ++ rest ∧
      flags.length = fams.length ∧ rest.length = d0 ∧
      sel.Sublist fams ∧ sel.length = P ∧ st' = ⟨(sel.flatten).reverse ++ rest, alt, sep⟩ := by
  obtain ⟨flags, rest, rfl, hfl, hrest, rfl⟩ := poolSelect_from_any E fams d0 hd off s alt sep st' h
  refine ⟨flags, rest, chosen E fams flags.reverse, rfl, hfl, hrest, chosen_sublist E _ _, ?_, rfl⟩
  simp only [List.length_append, List.length_reverse, chosen_flatten_length E m fams _ hU,
    hrest] at hlen
  have : m * (chosen E fams flags.reverse).length = m * P := by omega
  exact Nat.eq_of_mul_eq_mul_left hm this

end Gate
