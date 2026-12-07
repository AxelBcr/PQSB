/-
The gate of `gate-private-choices.md` §4c in the model of `XScript.lean`, from any stack.

A gate is, in the order of its script:

* its lead: nothing, one separator, or a choice of 2, 3 or 4 branches behind `OP_IF`, each with a
  separator (or none) and the hash of its secret, then `OP_SWAP OP_HASH160 OP_EQUALVERIFY`;
* its table in banks, the pick and the drops, as before;
* the first check, and the second with the length test inside it. The limit is a constant of the
  script or is taken from the alt stack;
* its middle: one separator, or `OP_2ROT` and a choice of 2, 3 or 4 with its secret test. A
  choice of 2 tests the secret with `OP_SWAP`. A choice of 3 or 4 has two branch items, which
  `OP_2ROT` lifts, and fetches the secret with `5 OP_ROLL`; in a choice of 3 the branch that has
  one `OP_IF` in front of it drops the second item;
* the last two checks.

`xgate_sound`: if a gate runs to its end from any stack, the stack held the gate's items, and the
gate's conditions hold, with the two checks in front taken at the place of the lead branch that
ran, and the two at the end at the place of the middle branch that ran.
-/
import GateProof.XScript

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### The secret test -/

/-- `OP_SWAP OP_HASH160 OP_EQUALVERIFY`: the item under the top hashes to the top. -/
def secretOps : List XOp := [XOp.swap, XOp.base Op.hash160, XOp.base Op.equalVerify]

theorem secret_from_any (E : Env n Ty) (s alt : List Bytes) (sep : ℕ) (st' : XState)
    (h : xrunOps E secretOps ⟨s, alt, sep⟩ = some st') :
    ∃ hh u rest, s = hh :: u :: rest ∧ E.hash160 u = hh ∧ st' = ⟨rest, alt, sep⟩ := by
  match s with
  | [] => simp [secretOps, xrunOps, xstep] at h
  | [_] => simp [secretOps, xrunOps, xstep] at h
  | hh :: u :: rest =>
    simp only [secretOps, xrunOps, xstep, stepOp, Option.map_some, Option.bind_some] at h
    by_cases hc : hh = E.hash160 u
    · simp only [hc, if_true, Option.map_some, Option.bind_some, Option.some.injEq] at h
      exact ⟨hh, u, rest, rfl, hc.symm, h.symm⟩
    · simp [hc] at h

/-- `5 OP_ROLL OP_HASH160 OP_EQUALVERIFY`: the item under the top and four more hashes to the
top. A middle choice of 3 or 4 fetches its secret so, from under the gate's four items. -/
def rollSecretOps : List XOp :=
  [XOp.base (Op.num 5), XOp.base Op.roll, XOp.base Op.hash160, XOp.base Op.equalVerify]

theorem rollSecret_from_any (E : Env n Ty) (hh B H A T : Bytes) (s alt : List Bytes) (sep : ℕ)
    (st' : XState)
    (h : xrunOps E rollSecretOps ⟨hh :: B :: H :: A :: T :: s, alt, sep⟩ = some st') :
    ∃ u rest, s = u :: rest ∧ E.hash160 u = hh ∧ st' = ⟨B :: H :: A :: T :: rest, alt, sep⟩ := by
  have h5 := E.numOf_ofNum 5 (by norm_num)
  match s with
  | [] => simp [rollSecretOps, xrunOps, xstep, stepOp, h5] at h
  | u :: rest =>
    simp only [rollSecretOps, xrunOps, xstep, stepOp, h5, Option.map_some, Option.bind_some,
      List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero] at h
    by_cases hc : hh = E.hash160 u
    · simp only [hc, if_true, Option.map_some, Option.bind_some, Option.some.injEq] at h
      exact ⟨u, rest, rfl, hc.symm, h.symm⟩
    · simp [hc] at h

/-! ### A branch of a choice -/

/-- The code of a branch: a separator or none, and the hash of the branch's secret. -/
def choiceCode (a : Bool × Bytes) : Prog :=
  if a.1 then .sep (.op (.base (.push a.2)) .done) else .op (.base (.push a.2)) .done

/-- Where the script code starts once a branch has run: after its separator, or where it started
before when the branch has none. `p` is the branch with the byte at which it stands. -/
def place (p : ℕ × Bool × Bytes) (sep0 : ℕ) : ℕ := if p.2.1 then p.1 + 1 else sep0

theorem run_choiceCode (E : Env n Ty) (a : Bool × Bytes) (off : ℕ) (st : XState) :
    xrun E (choiceCode a) off st = some ⟨a.2 :: st.stack, st.alt, place (off, a) st.sep⟩ := by
  obtain ⟨b, hh⟩ := a
  cases b <;> simp [choiceCode, xrun, xstep, stepOp, place]

/-- A choice: the branches, then the secret test. -/
def choiceProg (t : Tree (Bool × Bytes)) : Prog := t.prog choiceCode ++ opsProg secretOps

/-- **A choice, from any stack.** If a choice runs to its end, the stack was items for the branch
points, then an item that hashes to the hash of the branch that ran, then a rest. The script code
then starts at that branch's place. -/
theorem choice_from_any (E : Env n Ty) (t : Tree (Bool × Bytes)) (off : ℕ) (st st' : XState)
    (h : xrun E (choiceProg t) off st = some st') :
    ∃ p ∈ t.leaves choiceCode off, ∃ sels u rest, st.stack = sels ++ u :: rest ∧
      E.hash160 u = p.2.2 ∧ st' = ⟨rest, st.alt, place p st.sep⟩ := by
  unfold choiceProg at h
  rw [xrun_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, sels, rest0, hstack, hrun⟩ := tree_run E choiceCode t off st st1 h1
  rw [run_choiceCode] at hrun
  obtain rfl := Option.some.inj hrun
  rw [xrun_opsProg] at h2
  obtain ⟨hh, u, rest, hshape, hu, rfl⟩ := secret_from_any E _ _ _ st' h2
  simp only [List.cons.injEq] at hshape
  obtain ⟨rfl, rfl⟩ := hshape
  exact ⟨p, hp, sels, u, rest, hstack, hu, rfl⟩

/-! ### The table -/

/-- The code of a bank: its hashes, pushed. -/
def bankCode (hs : List Bytes) : Prog := opsProg (hs.map fun h => XOp.base (Op.push h))

theorem run_bankCode (E : Env n Ty) (hs : List Bytes) (off : ℕ) (st : XState) :
    xrun E (bankCode hs) off st = some ⟨hs.reverse ++ st.stack, st.alt, st.sep⟩ := by
  have : (hs.map fun h => XOp.base (Op.push h)) = (hs.map Op.push).map XOp.base := by
    simp [List.map_map]
  rw [bankCode, xrun_opsProg, this, xrunOps_base, run_pushes]
  rfl

/-- The table, the pick and the drops. -/
def bankPick (bank : Tree (List Bytes)) (m : ℕ) : Prog :=
  bank.prog bankCode ++ opsProg ((pickCoreTight m ++ dropOps (m - 1)).map XOp.base)

/-- **The table, from any stack.** If the table and its pick run to the end, the stack was items
for the banks, an index, then `B`, then an opening `H` whose hash is in the bank that was
reached. -/
theorem bankPick_from_any (E : Env n Ty) (bank : Tree (List Bytes)) (m : ℕ)
    (hU : ∀ hs ∈ bank.items, hs.length = m) (hm : 1 ≤ m) (hsz : m + 1 < 2 ^ 31) (off : ℕ)
    (st st' : XState) (h : xrun E (bankPick bank m) off st = some st') :
    ∃ sels a B H rest, st.stack = sels ++ a :: B :: H :: rest ∧
      (∃ hs ∈ bank.items, E.hash160 H ∈ hs) ∧ st' = ⟨B :: H :: rest, st.alt, st.sep⟩ := by
  unfold bankPick at h
  rw [xrun_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, sels, rest0, hstack, hrun⟩ := tree_run E bankCode bank off st st1 h1
  have hmem : p.2 ∈ bank.items := by
    rw [← Tree.leaves_items bankCode bank off]
    exact List.mem_map_of_mem hp
  have hlen := hU p.2 hmem
  rw [run_bankCode] at hrun
  obtain rfl := Option.some.inj hrun
  rw [xrun_opsProg, xrunOps_base] at h2
  have hops : run E (pickCoreTight m ++ dropOps (m - 1)) ⟨p.2.reverse ++ rest0, st.sep⟩ =
      run E (tightPickOps p.2) ⟨rest0, st.sep⟩ := by
    unfold tightPickOps
    rw [run_append (a := p.2.map Op.push), run_pushes, Option.bind_some, hlen]
  rw [hops] at h2
  obtain ⟨s2, hs2, rfl⟩ := Option.map_eq_some_iff.mp h2
  have hne : p.2 ≠ [] := by
    intro h0; rw [h0] at hlen; simp at hlen; omega
  obtain ⟨a, B, H, rest, ka, rfl, -, hentry, rfl⟩ :=
    pick_from_any E p.2 hne (by omega) rest0 st.sep s2 hs2
  exact ⟨sels, a, B, H, rest, hstack, ⟨p.2, hmem, List.mem_reverse.mp (List.mem_of_getElem? hentry)⟩,
    rfl⟩

/-! ### The two checks in front, with the length test inside the second -/

/-- Where a gate's limit comes from, and how `T` is tested against it. The limit is a constant of
the script or comes from the alt stack. The test is "at most the limit", or, in the two forms
`fixedEq` and `altEq`, "exactly the limit". `plain` is a constant limit with the length test in
front of the two checks, on a copy of its own, as `Tight.lean` has it: `gate_lock.py` builds that
order where it is not asked to fold the test. -/
inductive CapSrc
  | fixed (cap : ℕ)
  | alt
  | fixedEq (cap : ℕ)
  | altEq
  | plain (cap : ℕ)

def capOp : CapSrc → XOp
  | .fixed c => .base (.num c)
  | .alt => .fromAlt
  | .fixedEq c => .base (.num c)
  | .altEq => .fromAlt
  | .plain c => .base (.num c)

/-- The test: `OP_LESSTHANOREQUAL OP_VERIFY`, or `OP_EQUALVERIFY` on the bytes of the two
numbers. -/
def testOps : CapSrc → List XOp
  | .fixed _ => [Op.lessThanOrEqual, Op.verify].map XOp.base
  | .alt => [Op.lessThanOrEqual, Op.verify].map XOp.base
  | .fixedEq _ => [XOp.base Op.equalVerify]
  | .altEq => [XOp.base Op.equalVerify]
  | .plain _ => [Op.lessThanOrEqual, Op.verify].map XOp.base

/-- The gate asks for an exact length. -/
def CapSrc.exact : CapSrc → Prop
  | .fixedEq _ => True
  | .altEq => True
  | _ => False

/-- The gate takes its limit from the alt stack. -/
def CapSrc.fromAlt : CapSrc → Bool
  | .alt => true
  | .altEq => true
  | _ => false

/-- The limit `c` that a gate read, and the alt stack before and after. -/
def CapRead (E : Env n Ty) : CapSrc → List Bytes → List Bytes → ℕ → Prop
  | .fixed c0, alt, alt', c => c = c0 ∧ alt' = alt
  | .alt, alt, alt', c => ∃ a, alt = a :: alt' ∧ E.numOf a = some c
  | .fixedEq c0, alt, alt', c => c = c0 ∧ alt' = alt
  | .altEq, alt, alt', c => ∃ a, alt = a :: alt' ∧ E.numOf a = some c
  | .plain c0, alt, alt', c => c = c0 ∧ alt' = alt

/-- `OP_OVER 3 OP_PICK OP_CHECKSIGVERIFY 3 OP_PICK OP_SIZE <limit> <test> OP_OVER
OP_CHECKSIGVERIFY`, where the limit is a constant or `OP_FROMALTSTACK`, and the test is
`OP_LESSTHANOREQUAL OP_VERIFY` or `OP_EQUALVERIFY`. -/
def foldedXOps (src : CapSrc) : List XOp :=
  checkHA.map XOp.base ++ ([Op.num 3, Op.pick, Op.size].map XOp.base ++
    (capOp src :: (testOps src ++ checkCopy.map XOp.base)))

/-- The constant limit of a gate, where it has one. -/
def CapSrc.const : CapSrc → Option ℕ
  | .fixed c => some c
  | .fixedEq c => some c
  | .plain c => some c
  | _ => none

theorem checkHA_from_any (E : Env n Ty) (s : List Bytes) (sep : ℕ) (st' : State)
    (h : run E checkHA ⟨s, sep⟩ = some st') :
    ∃ B H A rest, s = B :: H :: A :: rest ∧ CheckSig E sep H A ∧ st' = ⟨s, sep⟩ := by
  match s with
  | [] => rw [run_checkHA_short E [] (by simp)] at h; exact absurd h (by simp)
  | [a] => rw [run_checkHA_short E [a] (by simp)] at h; exact absurd h (by simp)
  | [a, b] => rw [run_checkHA_short E [a, b] (by simp)] at h; exact absurd h (by simp)
  | B :: H :: A :: rest =>
    rw [run_checkHA] at h
    by_cases c : CheckSig E sep H A
    · rw [if_pos c] at h; exact ⟨B, H, A, rest, rfl, c, (Option.some.inj h).symm⟩
    · rw [if_neg c] at h; exact absurd h (by simp)

theorem pickSize_from_any (E : Env n Ty) (B H A : Bytes) (rest : List Bytes) (sep : ℕ)
    (st' : State) (h : run E [Op.num 3, Op.pick, Op.size] ⟨B :: H :: A :: rest, sep⟩ = some st') :
    ∃ T rest', rest = T :: rest' ∧ T.length < 2 ^ 31 ∧
      st' = ⟨E.ofNum T.length :: T :: B :: H :: A :: T :: rest', sep⟩ := by
  have h3 := E.numOf_ofNum 3 (by norm_num)
  match rest with
  | [] => simp [run, stepOp, h3] at h
  | T :: rest' =>
    by_cases hT : T.length < 2147483648
    · simp [run, stepOp, h3, hT] at h
      exact ⟨T, rest', rfl, hT, h.symm⟩
    · simp [run, stepOp, h3, hT] at h

theorem leVerify_from_any (E : Env n Ty) (a : Bytes) (len : ℕ) (hlen : len < 2 ^ 31)
    (s : List Bytes) (sep : ℕ) (st' : State)
    (h : run E [Op.lessThanOrEqual, Op.verify] ⟨a :: E.ofNum len :: s, sep⟩ = some st') :
    ∃ c, E.numOf a = some c ∧ len ≤ c ∧ st' = ⟨s, sep⟩ := by
  have hl := E.numOf_ofNum len hlen
  cases hc : E.numOf a with
  | none => simp [run, stepOp, hl, hc] at h
  | some c =>
    by_cases hle : len ≤ c
    · simp only [run, stepOp, hl, hc, Option.bind_some, Option.map_some, hle, if_true,
        E.truthy_one, Option.some.injEq] at h
      exact ⟨c, rfl, hle, h.symm⟩
    · simp [run, stepOp, hl, hc, hle, E.truthy_zero] at h

theorem eqVerify_from_any (E : Env n Ty) (a l : Bytes) (s : List Bytes) (sep : ℕ) (st' : State)
    (h : run E [Op.equalVerify] ⟨a :: l :: s, sep⟩ = some st') : l = a ∧ st' = ⟨s, sep⟩ := by
  by_cases hc : l = a
  · simp only [run, stepOp, hc, if_true, Option.bind_some, Option.some.injEq] at h
    exact ⟨hc, h.symm⟩
  · simp [run, stepOp, hc] at h

/-- **The two checks in front, from any stack.** If they run to the end, the stack is `B`, `H`,
`A`, `T` and a rest, the limit that was read is at least the length of `T`, and equal to it where
the gate asks for an exact length, both checks hold, and the stack is as it was. -/
theorem folded_from_any (E : Env n Ty) (src : CapSrc) (hsrc : ∀ c0, src.const = some c0 → c0 < 2 ^ 31)
    (s alt : List Bytes) (sep : ℕ) (st' : XState)
    (h : xrunOps E (foldedXOps src) ⟨s, alt, sep⟩ = some st') :
    ∃ B H A T rest alt' c, s = B :: H :: A :: T :: rest ∧ CapRead E src alt alt' c ∧
      T.length ≤ c ∧ (src.exact → T.length = c) ∧ CheckSig E sep H A ∧ CheckSig E sep T B ∧
      st' = ⟨s, alt', sep⟩ := by
  unfold foldedXOps at h
  rw [xrunOps_append, xrunOps_base] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s1, hs1, rfl⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨B, H, A, rest0, rfl, c1, rfl⟩ := checkHA_from_any E s sep s1 hs1
  rw [xrunOps_append, xrunOps_base] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨s2, hs2, rfl⟩ := Option.map_eq_some_iff.mp h3
  obtain ⟨T, rest, rfl, hT, rfl⟩ := pickSize_from_any E B H A rest0 sep s2 hs2
  -- the second check, on the copy
  have copy : ∀ (alt' : List Bytes),
      xrunOps E (checkCopy.map XOp.base) ⟨T :: B :: H :: A :: T :: rest, alt', sep⟩ = some st' →
      CheckSig E sep T B ∧ st' = ⟨B :: H :: A :: T :: rest, alt', sep⟩ := by
    intro alt' hk
    rw [xrunOps_base] at hk
    obtain ⟨s4, hs4, rfl⟩ := Option.map_eq_some_iff.mp hk
    rw [run_checkCopy] at hs4
    by_cases c2 : CheckSig E sep T B
    · rw [if_pos c2] at hs4
      obtain rfl := Option.some.inj hs4
      exact ⟨c2, rfl⟩
    · rw [if_neg c2] at hs4; exact absurd hs4 (by simp)
  -- the test "at most"
  have keyLe : ∀ (a : Bytes) (alt' : List Bytes),
      xrunOps E ([Op.lessThanOrEqual, Op.verify].map XOp.base ++ checkCopy.map XOp.base)
        ⟨a :: E.ofNum T.length :: T :: B :: H :: A :: T :: rest, alt', sep⟩ = some st' →
      ∃ c, E.numOf a = some c ∧ T.length ≤ c ∧ CheckSig E sep T B ∧
        st' = ⟨B :: H :: A :: T :: rest, alt', sep⟩ := by
    intro a alt' hk
    rw [xrunOps_append, xrunOps_base] at hk
    obtain ⟨st3, h5, h6⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨s3, hs3, rfl⟩ := Option.map_eq_some_iff.mp h5
    obtain ⟨c, hc, hle, rfl⟩ := leVerify_from_any E a T.length hT _ sep s3 hs3
    obtain ⟨c2, rfl⟩ := copy alt' h6
    exact ⟨c, hc, hle, c2, rfl⟩
  -- the test "exactly"
  have keyEq : ∀ (a : Bytes) (alt' : List Bytes),
      xrunOps E ([XOp.base Op.equalVerify] ++ checkCopy.map XOp.base)
        ⟨a :: E.ofNum T.length :: T :: B :: H :: A :: T :: rest, alt', sep⟩ = some st' →
      E.numOf a = some T.length ∧ CheckSig E sep T B ∧
        st' = ⟨B :: H :: A :: T :: rest, alt', sep⟩ := by
    intro a alt' hk
    have : [XOp.base Op.equalVerify] = [Op.equalVerify].map XOp.base := rfl
    rw [this, xrunOps_append, xrunOps_base] at hk
    obtain ⟨st3, h5, h6⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨s3, hs3, rfl⟩ := Option.map_eq_some_iff.mp h5
    obtain ⟨heq, rfl⟩ := eqVerify_from_any E a _ _ sep s3 hs3
    obtain ⟨c2, rfl⟩ := copy alt' h6
    exact ⟨by rw [← heq, E.numOf_ofNum T.length hT], c2, rfl⟩
  cases src with
  | fixed c0 =>
    simp only [capOp, testOps, xrunOps, xstep, stepOp, Option.map_some, Option.bind_some] at h4
    obtain ⟨c, hc, hle, c2, rfl⟩ := keyLe _ _ h4
    rw [E.numOf_ofNum c0 (hsrc c0 rfl)] at hc
    obtain rfl := Option.some.inj hc
    exact ⟨B, H, A, T, rest, alt, c0, rfl, ⟨rfl, rfl⟩, hle, fun h => absurd h (by simp [CapSrc.exact]),
      c1, c2, rfl⟩
  | alt =>
    match alt with
    | [] => simp [capOp, xrunOps, xstep] at h4
    | a :: alt' =>
      simp only [capOp, testOps, xrunOps, xstep, Option.bind_some] at h4
      obtain ⟨c, hc, hle, c2, rfl⟩ := keyLe _ _ h4
      exact ⟨B, H, A, T, rest, alt', c, rfl, ⟨a, rfl, hc⟩, hle,
        fun h => absurd h (by simp [CapSrc.exact]), c1, c2, rfl⟩
  | fixedEq c0 =>
    simp only [capOp, testOps, xrunOps, xstep, stepOp, Option.map_some, Option.bind_some] at h4
    obtain ⟨hc, c2, rfl⟩ := keyEq _ _ h4
    rw [E.numOf_ofNum c0 (hsrc c0 rfl)] at hc
    obtain hc' := Option.some.inj hc
    exact ⟨B, H, A, T, rest, alt, c0, rfl, ⟨rfl, rfl⟩, by omega, fun _ => hc'.symm, c1, c2, rfl⟩
  | altEq =>
    match alt with
    | [] => simp [capOp, xrunOps, xstep] at h4
    | a :: alt' =>
      simp only [capOp, testOps, xrunOps, xstep, Option.bind_some] at h4
      obtain ⟨hc, c2, rfl⟩ := keyEq _ _ h4
      exact ⟨B, H, A, T, rest, alt', T.length, rfl, ⟨a, rfl, hc⟩, le_refl _, fun _ => rfl, c1, c2,
        rfl⟩
  | plain c0 =>
    simp only [capOp, testOps, xrunOps, xstep, stepOp, Option.map_some, Option.bind_some] at h4
    obtain ⟨c, hc, hle, c2, rfl⟩ := keyLe _ _ h4
    rw [E.numOf_ofNum c0 (hsrc c0 rfl)] at hc
    obtain rfl := Option.some.inj hc
    exact ⟨B, H, A, T, rest, alt, c0, rfl, ⟨rfl, rfl⟩, hle, fun h => absurd h (by simp [CapSrc.exact]),
      c1, c2, rfl⟩

/-- The two checks in front as the script has them: folded, or for `plain` the length test first
and then the two checks. -/
def frontOps : CapSrc → List XOp
  | .plain c => (sizeCheck c ++ checksTightX).map XOp.base
  | src => foldedXOps src

/-- **The two checks in front, in either order, from any stack.** The statement of
`folded_from_any`, for the order that the gate has. For `plain` it follows from
`run_foldedX_eq`: the two orders do the same on every stack. -/
theorem front_from_any (E : Env n Ty) (src : CapSrc) (hsrc : ∀ c0, src.const = some c0 → c0 < 2 ^ 31)
    (s alt : List Bytes) (sep : ℕ) (st' : XState)
    (h : xrunOps E (frontOps src) ⟨s, alt, sep⟩ = some st') :
    ∃ B H A T rest alt' c, s = B :: H :: A :: T :: rest ∧ CapRead E src alt alt' c ∧
      T.length ≤ c ∧ (src.exact → T.length = c) ∧ CheckSig E sep H A ∧ CheckSig E sep T B ∧
      st' = ⟨s, alt', sep⟩ := by
  cases src with
  | plain c0 =>
    have hc0 := hsrc c0 rfl
    have hfold : xrunOps E (foldedXOps (.fixed c0)) ⟨s, alt, sep⟩ = some st' := by
      have e : foldedXOps (.fixed c0) = (foldedX c0).map XOp.base := rfl
      rw [e, xrunOps_base, run_foldedX_eq E c0 hc0, ← xrunOps_base]
      exact h
    obtain ⟨B, H, A, T, rest, alt', c, hs, hread, hle, -, c1, c2, hst⟩ :=
      folded_from_any E (.fixed c0) (fun c1 h1 => by
        simp only [CapSrc.const, Option.some.injEq] at h1; omega) s alt sep st' hfold
    exact ⟨B, H, A, T, rest, alt', c, hs, hread, hle, fun h => absurd h (by simp [CapSrc.exact]),
      c1, c2, hst⟩
  | fixed c0 => exact folded_from_any E _ hsrc s alt sep st' h
  | alt => exact folded_from_any E _ hsrc s alt sep st' h
  | fixedEq c0 => exact folded_from_any E _ hsrc s alt sep st' h
  | altEq => exact folded_from_any E _ hsrc s alt sep st' h

/-! ### The middle -/

/-- What stands between the second and the third check: one separator, or `OP_2ROT` and a choice
of two with its secret test. -/
inductive Mid
  | sep
  | choice (a b : Bool × Bytes)
  | three (hh hl l : Bool × Bytes)
  | four (hh hl lh ll : Bool × Bytes)

/-- The four branches of a middle choice of 4, behind two levels of `OP_IF`. -/
def fourTree (hh hl lh ll : Bool × Bytes) : Tree (Bool × Bytes) :=
  .node (.node (.leaf hh) (.leaf hl)) (.node (.leaf lh) (.leaf ll))

/-- The branches of a middle choice of 3: two behind a second `OP_IF`, and one that starts with
an `OP_DROP`. -/
def threeProg (hh hl l : Bool × Bytes) : Prog :=
  .ite (.ite (choiceCode hh) (choiceCode hl) .done) (.op (.base .drop) (choiceCode l)) .done

/-- The branches of a choice of 3 that starts at byte `off`, each with the byte at which its
separator stands, or its hash where it has no separator. For the third branch that is the byte
after its `OP_DROP`. -/
def threeLeaves (hh hl l : Bool × Bytes) (off : ℕ) : List (ℕ × Bool × Bytes) :=
  [(off + 2, hh), (off + 2 + (choiceCode hh).bytes.length + 1, hl),
    (off + 1 + (Prog.ite (choiceCode hh) (choiceCode hl) .done).bytes.length + 1 + 1, l)]

def Mid.prog : Mid → Prog
  | .sep => .sep .done
  | .choice a b => .op .twoRot (choiceProg (.node (.leaf a) (.leaf b)))
  | .three hh hl l => .op .twoRot (threeProg hh hl l ++ opsProg rollSecretOps)
  | .four hh hl lh ll =>
      .op .twoRot ((fourTree hh hl lh ll).prog choiceCode ++ opsProg rollSecretOps)

/-- The branch of a middle choice that ran, with its secret, or nothing where there is one
separator. -/
def MidOK (E : Env n Ty) : Mid → ℕ → ℕ → Option ((ℕ × Bool × Bytes) × Bytes) → ℕ → Prop
  | .sep, off, _, none, posY => posY = off + 1
  | .choice a b, off, posX, some (p, u), posY =>
      p ∈ (Tree.node (.leaf a) (.leaf b)).leaves choiceCode (off + 1) ∧ E.hash160 u = p.2.2 ∧
        posY = place p posX
  | .three hh hl l, off, posX, some (p, u), posY =>
      p ∈ threeLeaves hh hl l (off + 1) ∧ E.hash160 u = p.2.2 ∧ posY = place p posX
  | .four hh hl lh ll, off, posX, some (p, u), posY =>
      p ∈ (fourTree hh hl lh ll).leaves choiceCode (off + 1) ∧ E.hash160 u = p.2.2 ∧
        posY = place p posX
  | _, _, _, _, _ => False

/-- **The middle, from any stack with the gate's four items on top.** One separator leaves the
stack. A choice takes its selector and its secret from under the four items. -/
theorem mid_from_any (E : Env n Ty) (mid : Mid) (off : ℕ) (B H A T : Bytes) (s alt : List Bytes)
    (sep : ℕ) (st' : XState)
    (h : xrun E mid.prog off ⟨B :: H :: A :: T :: s, alt, sep⟩ = some st') :
    ∃ md post rest posY, s = post ++ rest ∧ MidOK E mid off sep md posY ∧
      st' = ⟨B :: H :: A :: T :: rest, alt, posY⟩ := by
  cases mid with
  | sep =>
    simp only [Mid.prog, xrun, Option.some.injEq] at h
    exact ⟨none, [], s, off + 1, rfl, rfl, h.symm⟩
  | choice a b =>
    match s with
    | [] => simp [Mid.prog, xrun, xstep] at h
    | [_] => simp [Mid.prog, xrun, xstep] at h
    | c :: u0 :: s' =>
      simp only [Mid.prog, xrun, xstep, Option.bind_some, choiceProg, Tree.prog] at h
      rw [xrun_append] at h
      obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      rw [xrun_opsProg] at h2
      simp only [xrun, run_choiceCode] at h1
      by_cases hc : E.truthy c
      · simp only [hc, if_true, Option.bind_some, Option.some.injEq] at h1
        subst h1
        obtain ⟨hh, u, rest, hshape, hu, rfl⟩ := secret_from_any E _ _ _ st' h2
        simp only [List.cons.injEq] at hshape
        obtain ⟨rfl, rfl, rfl⟩ := hshape
        exact ⟨some ((_, a), u0), [c, u0], s', _, rfl,
          ⟨by simp [Tree.leaves, XOp.bytes], hu, rfl⟩, rfl⟩
      · simp only [hc, Bool.false_eq_true, if_false, Option.bind_some, Option.some.injEq] at h1
        subst h1
        obtain ⟨hh, u, rest, hshape, hu, rfl⟩ := secret_from_any E _ _ _ st' h2
        simp only [List.cons.injEq] at hshape
        obtain ⟨rfl, rfl, rfl⟩ := hshape
        exact ⟨some ((_, b), u0), [c, u0], s', _, rfl,
          ⟨by simp [Tree.leaves, Tree.prog, XOp.bytes], hu, rfl⟩, rfl⟩
  | three hh hl l =>
    match s with
    | [] => simp [Mid.prog, xrun, xstep] at h
    | [_] => simp [Mid.prog, xrun, xstep] at h
    | c :: x :: s' =>
      simp only [Mid.prog, xrun, xstep, Option.bind_some] at h
      rw [xrun_append] at h
      obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      rw [xrun_opsProg] at h2
      simp only [threeProg, xrun, run_choiceCode] at h1
      by_cases hc : E.truthy c
      · by_cases hx : E.truthy x
        · simp only [hc, hx, if_true, Option.bind_some, Option.some.injEq] at h1
          subst h1
          obtain ⟨u, rest, rfl, hu, rfl⟩ := rollSecret_from_any E _ B H A T s' _ _ st' h2
          exact ⟨some ((_, hh), u), [c, x, u], rest, _, rfl,
            ⟨by simp [threeLeaves, XOp.bytes], hu, rfl⟩, rfl⟩
        · simp only [hc, hx, if_true, Bool.false_eq_true, if_false, Option.bind_some,
            Option.some.injEq] at h1
          subst h1
          obtain ⟨u, rest, rfl, hu, rfl⟩ := rollSecret_from_any E _ B H A T s' _ _ st' h2
          exact ⟨some ((_, hl), u), [c, x, u], rest, _, rfl,
            ⟨by simp [threeLeaves, XOp.bytes], hu, rfl⟩, rfl⟩
      · simp only [hc, Bool.false_eq_true, if_false, xstep, stepOp, Option.map_some,
          Option.bind_some, Option.some.injEq] at h1
        subst h1
        obtain ⟨u, rest, rfl, hu, rfl⟩ := rollSecret_from_any E _ B H A T s' _ _ st' h2
        exact ⟨some ((_, l), u), [c, x, u], rest, _, rfl,
          ⟨by simp [threeLeaves, XOp.bytes, Prog.bytes, Op.bytes], hu, rfl⟩, rfl⟩
  | four hh hl lh ll =>
    match s with
    | [] => simp [Mid.prog, xrun, xstep] at h
    | [_] => simp [Mid.prog, xrun, xstep] at h
    | c :: x :: s' =>
      simp only [Mid.prog, xrun, xstep, Option.bind_some] at h
      rw [xrun_append] at h
      obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      rw [xrun_opsProg] at h2
      simp only [fourTree, Tree.prog, xrun, run_choiceCode] at h1
      by_cases hc : E.truthy c <;> by_cases hx : E.truthy x
      · simp only [hc, hx, if_true, Option.bind_some, Option.some.injEq] at h1
        subst h1
        obtain ⟨u, rest, rfl, hu, rfl⟩ := rollSecret_from_any E _ B H A T s' _ _ st' h2
        exact ⟨some ((_, hh), u), [c, x, u], rest, _, rfl,
          ⟨by simp [fourTree, Tree.leaves, XOp.bytes], hu, rfl⟩, rfl⟩
      · simp only [hc, hx, if_true, Bool.false_eq_true, if_false, Option.bind_some,
          Option.some.injEq] at h1
        subst h1
        obtain ⟨u, rest, rfl, hu, rfl⟩ := rollSecret_from_any E _ B H A T s' _ _ st' h2
        exact ⟨some ((_, hl), u), [c, x, u], rest, _, rfl,
          ⟨by simp [fourTree, Tree.leaves, Tree.prog, XOp.bytes], hu, rfl⟩, rfl⟩
      · simp only [hc, hx, if_true, Bool.false_eq_true, if_false, Option.bind_some,
          Option.some.injEq] at h1
        subst h1
        obtain ⟨u, rest, rfl, hu, rfl⟩ := rollSecret_from_any E _ B H A T s' _ _ st' h2
        exact ⟨some ((_, lh), u), [c, x, u], rest, _, rfl,
          ⟨by simp [fourTree, Tree.leaves, Tree.prog, XOp.bytes], hu, rfl⟩, rfl⟩
      · simp only [hc, hx, Bool.false_eq_true, if_false, Option.bind_some,
          Option.some.injEq] at h1
        subst h1
        obtain ⟨u, rest, rfl, hu, rfl⟩ := rollSecret_from_any E _ B H A T s' _ _ st' h2
        exact ⟨some ((_, ll), u), [c, x, u], rest, _, rfl,
          ⟨by simp [fourTree, Tree.leaves, Tree.prog, XOp.bytes], hu, rfl⟩, rfl⟩

/-! ### The lead -/

/-- What stands at the start of a gate: nothing, one separator, or a choice. -/
inductive Lead
  | none
  | sep
  | choice (t : Tree (Bool × Bytes))

def Lead.prog : Lead → Prog
  | .none => .done
  | .sep => .sep .done
  | .choice t => choiceProg t

/-- The branch of the lead that ran, with its secret, or nothing where there is no choice; and
where the script code then starts. With no separator at all it starts where it started before:
for the first gate that is the first byte of the script. -/
def LeadOK (E : Env n Ty) : Lead → ℕ → ℕ → Option ((ℕ × Bool × Bytes) × Bytes) → ℕ → Prop
  | .none, _, sep0, none, posX => posX = sep0
  | .sep, off, _, none, posX => posX = off + 1
  | .choice t, off, sep0, some (p, u), posX =>
      p ∈ t.leaves choiceCode off ∧ E.hash160 u = p.2.2 ∧ posX = place p sep0
  | _, _, _, _, _ => False

theorem lead_from_any (E : Env n Ty) (lead : Lead) (off : ℕ) (st st' : XState)
    (h : xrun E lead.prog off st = some st') :
    ∃ ld pre posX, st.stack = pre ++ st'.stack ∧ LeadOK E lead off st.sep ld posX ∧
      st' = ⟨st'.stack, st.alt, posX⟩ := by
  cases lead with
  | none =>
    simp only [Lead.prog, xrun, Option.some.injEq] at h
    subst h
    exact ⟨none, [], st.sep, rfl, rfl, rfl⟩
  | sep =>
    simp only [Lead.prog, xrun, Option.some.injEq] at h
    subst h
    exact ⟨none, [], off + 1, rfl, rfl, rfl⟩
  | choice t =>
    obtain ⟨p, hp, sels, u, rest, hstack, hu, rfl⟩ := choice_from_any E t off st st' h
    exact ⟨some (p, u), sels ++ [u], place p st.sep, by simp [hstack], ⟨hp, hu, rfl⟩, rfl⟩

/-! ### The gate -/

/-- A gate of the lock: its lead, its table with the number of hashes of a bank, where its limit
comes from, and its middle. -/
structure XGate where
  lead : Lead
  bank : Tree (List Bytes)
  m : ℕ
  cap : CapSrc
  mid : Mid

/-- The script of a gate up to its middle. -/
def XGate.pre (g : XGate) : Prog :=
  g.lead.prog ++ (bankPick g.bank g.m ++ opsProg (frontOps g.cap))

/-- The script of a gate. -/
def XGate.prog (g : XGate) : Prog :=
  g.pre ++ (g.mid.prog ++ opsProg (checksTightY.map XOp.base))

/-- The byte at which the middle of a gate stands, when the gate starts at byte `off`. -/
def XGate.midOff (g : XGate) (off : ℕ) : ℕ := off + g.pre.bytes.length

/-- Every bank has `m` hashes, `m` is at least 1, and `m + 1` and a limit that is a constant are
below 2^31. -/
def XGate.Valid (g : XGate) : Prop :=
  (∀ hs ∈ g.bank.items, hs.length = g.m) ∧ 1 ≤ g.m ∧ g.m + 1 < 2 ^ 31 ∧
    ∀ c0, g.cap.const = some c0 → c0 < 2 ^ 31

/-- What a run read at a gate: the gate's items, the branch of the lead and of the middle that
ran with the secrets shown for them, the limit that was read, and where the script code started
for the first two checks and for the last two. -/
structure XRead where
  w : GateItems
  lead : Option ((ℕ × Bool × Bytes) × Bytes)
  mid : Option ((ℕ × Bool × Bytes) × Bytes)
  cap : ℕ
  posX : ℕ
  posY : ℕ

/-- What a gate asks. The gate starts at byte `off`, the script code started at `sep0` before
it, and the alt stack goes from `alt` to `alt'`. -/
def XGateOK (E : Env n Ty) (g : XGate) (off sep0 : ℕ) (alt alt' : List Bytes) (r : XRead) : Prop :=
  LeadOK E g.lead off sep0 r.lead r.posX ∧
  (∃ hs ∈ g.bank.items, E.hash160 r.w.H ∈ hs) ∧
  CapRead E g.cap alt alt' r.cap ∧ r.w.T.length ≤ r.cap ∧
  (CheckSig E r.posX r.w.H r.w.A ∧ CheckSig E r.posX r.w.T r.w.B) ∧
  MidOK E g.mid (g.midOff off) r.posX r.mid r.posY ∧
  (CheckSig E r.posY r.w.H r.w.B ∧ CheckSig E r.posY r.w.T r.w.A) ∧
  (g.cap.exact → r.w.T.length = r.cap)

theorem final_from_any (E : Env n Ty) (B H A T : Bytes) (s : List Bytes) (sep : ℕ) (st' : State)
    (h : run E checksTightY ⟨B :: H :: A :: T :: s, sep⟩ = some st') :
    (CheckSig E sep H B ∧ CheckSig E sep T A) ∧ st' = ⟨s, sep⟩ := by
  rw [run_checksTightY] at h
  by_cases c : CheckSig E sep H B ∧ CheckSig E sep T A
  · rw [if_pos c] at h; exact ⟨c, (Option.some.inj h).symm⟩
  · rw [if_neg c] at h; exact absurd h (by simp)

/-- **One gate, from any stack.** If a gate runs to its end, the stack held, under the items of
its lead and of its banks, the index, `B`, `H`, `A` and `T`, then the items of its middle, and a
rest that the gate leaves. The gate's conditions hold: the opening hashes to an entry of the
table, `T` is within the limit that was read, the first two checks hold for the script code from
the place of the lead branch that ran, and the last two from the place of the middle branch that
ran. Where the gate asks for an exact length, `T` has exactly the length that was read. -/
theorem xgate_sound (E : Env n Ty) (g : XGate) (hg : g.Valid) (off : ℕ) (st st' : XState)
    (h : xrun E g.prog off st = some st') :
    ∃ r pre post rest alt',
      st.stack = pre ++ r.w.index :: r.w.B :: r.w.H :: r.w.A :: r.w.T :: (post ++ rest) ∧
      XGateOK E g off st.sep st.alt alt' r ∧ st' = ⟨rest, alt', r.posY⟩ := by
  obtain ⟨hU, hm, hsz, hcap⟩ := hg
  unfold XGate.prog at h
  rw [xrun_append] at h
  obtain ⟨st3, hpre, hpost⟩ := Option.bind_eq_some_iff.mp h
  unfold XGate.pre at hpre
  rw [xrun_append] at hpre
  obtain ⟨st1, h1, h1'⟩ := Option.bind_eq_some_iff.mp hpre
  obtain ⟨ld, pre0, posX, hstack0, hlead, hst1⟩ := lead_from_any E g.lead off st st1 h1
  rw [xrun_append] at h1'
  obtain ⟨st2, h2, h2'⟩ := Option.bind_eq_some_iff.mp h1'
  obtain ⟨sels, a, B, H, rest1, hstack1, hentry, rfl⟩ :=
    bankPick_from_any E g.bank g.m hU hm hsz _ st1 st2 h2
  rw [xrun_opsProg] at h2'
  obtain ⟨B', H', A, T, rest2, alt', c, hshape, hread, hle, hex, c1, c2, rfl⟩ :=
    front_from_any E g.cap hcap _ _ _ st3 h2'
  simp only [List.cons.injEq] at hshape
  obtain ⟨rfl, rfl, rfl⟩ := hshape
  rw [xrun_append] at hpost
  obtain ⟨st4, h4, h4'⟩ := Option.bind_eq_some_iff.mp hpost
  obtain ⟨md, post, rest, posY, rfl, hmid, rfl⟩ := mid_from_any E g.mid _ B H A T _ _ _ st4 h4
  rw [xrun_opsProg, xrunOps_base] at h4'
  obtain ⟨s5, hs5, rfl⟩ := Option.map_eq_some_iff.mp h4'
  obtain ⟨c34, rfl⟩ := final_from_any E B H A T rest posY s5 hs5
  have hsep1 : st1.sep = posX := by rw [hst1]
  have halt1 : st1.alt = st.alt := by rw [hst1]
  refine ⟨⟨⟨T, A, H, B, a⟩, ld, md, c, posX, posY⟩, pre0 ++ sels, post, rest, alt', ?_, ?_, rfl⟩
  · rw [hstack0, hstack1]; simp
  · rw [hsep1] at c1 c2 hmid
    rw [halt1] at hread
    exact ⟨hlead, hentry, hread, hle, ⟨c1, c2⟩, hmid, c34, hex⟩

end Gate
