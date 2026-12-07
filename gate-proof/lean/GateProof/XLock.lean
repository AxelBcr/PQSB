/-
The gate lock of `gate-private-choices.md` §4c in the model of `XScript.lean`: gates in a row, a
block of schedules in front that hands limits to the gates over the alt stack, and the end of the
script.

* `xgates_sound`: a row of gates that runs to its end, from any stack: the stack was laid out
  gate by gate and every gate's conditions hold.
* `sched_from_any`: the block of schedules ran one branch, the witness showed an item with that
  branch's hash, and the alt stack then holds that branch's limits, the first one on top.
  `schedR_from_any`: the same for the block in the order of `gate_lock.py`, which pushes the
  limits before the hash and fetches the secret with `OP_ROLL`.
* `xlock_sound`: the lock accepts a witness stack, whatever it holds.
* `XGatesRun.altRead`: the limits that gates read from the alt stack are, in order, the first
  limits of the schedule that ran. `altCaps_length`, `altCaps_met`: how many there are, and that
  some gate's `T` meets each.
-/
import GateProof.XGate

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### Gates in a row -/

def gatesProg : List XGate → Prog
  | [] => .done
  | g :: gs => g.prog ++ gatesProg gs

/-- The gates of a lock went through, the first starting at byte `off`: what each gate read, and
the state before and after. -/
inductive XGatesRun (E : Env n Ty) : ℕ → List XGate → XState → List XRead → XState → Prop
  | nil (off : ℕ) (st : XState) : XGatesRun E off [] st [] st
  | cons {off : ℕ} {g : XGate} {gs : List XGate} {st st' : XState} {r : XRead} {rs : List XRead}
      {pre post rest alt1 : List Bytes} :
      st.stack = pre ++ r.w.index :: r.w.B :: r.w.H :: r.w.A :: r.w.T :: (post ++ rest) →
      XGateOK E g off st.sep st.alt alt1 r →
      XGatesRun E (off + g.prog.bytes.length) gs ⟨rest, alt1, r.posY⟩ rs st' →
      XGatesRun E off (g :: gs) st (r :: rs) st'

/-- **A row of gates, from any stack.** -/
theorem xgates_sound (E : Env n Ty) :
    ∀ (gs : List XGate) (off : ℕ) (st st' : XState), (∀ g ∈ gs, g.Valid) →
      xrun E (gatesProg gs) off st = some st' → ∃ rs, XGatesRun E off gs st rs st'
  | [], off, st, st', _, h => by
    simp only [gatesProg, xrun, Option.some.injEq] at h
    subst h
    exact ⟨[], XGatesRun.nil off st⟩
  | g :: gs, off, st, st', hv, h => by
    simp only [gatesProg] at h
    rw [xrun_append] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, pre, post, rest, alt1, hstack, hok, rfl⟩ :=
      xgate_sound E g (hv g List.mem_cons_self) off st st1 h1
    obtain ⟨rs, hrun⟩ := xgates_sound E gs _ _ st'
      (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg')) h2
    exact ⟨r :: rs, XGatesRun.cons hstack hok hrun⟩

/-! ### The schedules -/

/-- The code of a schedule: the hash of its secret, then its limits. -/
def schedCode (a : Bytes × List ℕ) : Prog :=
  opsProg (XOp.base (Op.push a.1) :: a.2.map fun c => XOp.base (Op.num c))

/-- The block of schedules: the branches, `OP_TOALTSTACK` once for each limit, and the secret
test. -/
def schedProg (t : Tree (Bytes × List ℕ)) (k : ℕ) : Prog :=
  t.prog schedCode ++ opsProg (List.replicate k XOp.toAlt ++ secretOps)

theorem run_nums (E : Env n Ty) (cs : List ℕ) (s : List Bytes) (sep : ℕ) :
    run E (cs.map Op.num) ⟨s, sep⟩ = some ⟨(cs.map E.ofNum).reverse ++ s, sep⟩ := by
  induction cs generalizing s with
  | nil => rfl
  | cons c t ih => simp [run, stepOp, ih]

theorem run_schedCode (E : Env n Ty) (a : Bytes × List ℕ) (off : ℕ) (st : XState) :
    xrun E (schedCode a) off st =
      some ⟨(a.2.map E.ofNum).reverse ++ a.1 :: st.stack, st.alt, st.sep⟩ := by
  have : (XOp.base (Op.push a.1) :: a.2.map fun c => XOp.base (Op.num c)) =
      (Op.push a.1 :: a.2.map Op.num).map XOp.base := by simp [List.map_map]
  rw [schedCode, xrun_opsProg, this, xrunOps_base]
  simp only [run, stepOp, Option.bind_some, run_nums, Option.map_some]

theorem run_toAlts (E : Env n Ty) (sep : ℕ) :
    ∀ (xs s alt : List Bytes),
      xrunOps E (List.replicate xs.length XOp.toAlt) ⟨xs ++ s, alt, sep⟩ =
        some ⟨s, xs.reverse ++ alt, sep⟩
  | [], s, alt => rfl
  | x :: xs, s, alt => by
    simp only [List.length_cons, List.replicate_succ, xrunOps, List.cons_append, xstep,
      Option.bind_some]
    rw [run_toAlts E sep xs s (x :: alt)]
    simp

/-- **The schedules, from any stack.** If the block runs to its end and every branch has `k`
limits, the stack was items for the branch points, then an item that hashes to the hash of the
branch that ran, then a rest. The alt stack then holds that branch's limits on top, the first
limit uppermost. -/
theorem sched_from_any (E : Env n Ty) (t : Tree (Bytes × List ℕ)) (k : ℕ)
    (hk : ∀ a ∈ t.items, a.2.length = k) (off : ℕ) (st st' : XState)
    (h : xrun E (schedProg t k) off st = some st') :
    ∃ a ∈ t.items, ∃ sels u rest, st.stack = sels ++ u :: rest ∧ E.hash160 u = a.1 ∧
      st' = ⟨rest, a.2.map E.ofNum ++ st.alt, st.sep⟩ := by
  unfold schedProg at h
  rw [xrun_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, sels, rest0, hstack, hrun⟩ := tree_run E schedCode t off st st1 h1
  have hmem : p.2 ∈ t.items := by
    rw [← Tree.leaves_items schedCode t off]
    exact List.mem_map_of_mem hp
  rw [run_schedCode] at hrun
  obtain rfl := Option.some.inj hrun
  rw [xrun_opsProg, xrunOps_append] at h2
  have hlen : k = ((p.2.2.map E.ofNum).reverse).length := by simp [hk p.2 hmem]
  rw [hlen, run_toAlts, Option.bind_some, List.reverse_reverse] at h2
  obtain ⟨hh, u, rest, hshape, hu, rfl⟩ := secret_from_any E _ _ _ st' h2
  simp only [List.cons.injEq] at hshape
  obtain ⟨rfl, rfl⟩ := hshape
  exact ⟨p.2, hmem, sels, u, rest, hstack, hu, rfl⟩

/-! ### The schedules as `gate_lock.py` lays them out -/

/-- The code of a schedule in the other order: its limits, then the hash of its secret. -/
def schedCodeR (a : Bytes × List ℕ) : Prog :=
  opsProg (a.2.map (fun c => XOp.base (Op.num c)) ++ [XOp.base (Op.push a.1)])

/-- `<k + 1> OP_ROLL OP_HASH160 OP_EQUALVERIFY`: the item under the hash and `k` limits hashes to
the hash. -/
def rollOps (k : ℕ) : List XOp :=
  [XOp.base (Op.num (k + 1)), XOp.base Op.roll, XOp.base Op.hash160, XOp.base Op.equalVerify]

/-- The block of schedules in the order of `gate_lock.py`: the branches, each with its limits and
then its hash; the secret fetched from under them and tested; `OP_TOALTSTACK` once for each
limit. -/
def schedProgR (t : Tree (Bytes × List ℕ)) (k : ℕ) : Prog :=
  t.prog schedCodeR ++ opsProg (rollOps k ++ List.replicate k XOp.toAlt)

theorem run_schedCodeR (E : Env n Ty) (a : Bytes × List ℕ) (off : ℕ) (st : XState) :
    xrun E (schedCodeR a) off st =
      some ⟨a.1 :: ((a.2.map E.ofNum).reverse ++ st.stack), st.alt, st.sep⟩ := by
  have : (a.2.map (fun c => XOp.base (Op.num c)) ++ [XOp.base (Op.push a.1)]) =
      (a.2.map Op.num ++ [Op.push a.1]).map XOp.base := by simp [List.map_map]
  rw [schedCodeR, xrun_opsProg, this, xrunOps_base, run_append, run_nums]
  simp [run, stepOp]

theorem roll_from_any (E : Env n Ty) (hh : Bytes) (xs s alt : List Bytes) (sep : ℕ) (st' : XState)
    (hk : xs.length + 1 < 2 ^ 31)
    (h : xrunOps E (rollOps xs.length) ⟨hh :: (xs ++ s), alt, sep⟩ = some st') :
    ∃ u rest, s = u :: rest ∧ E.hash160 u = hh ∧ st' = ⟨xs ++ rest, alt, sep⟩ := by
  have hnum := E.numOf_ofNum (xs.length + 1) hk
  have hget : (hh :: (xs ++ s))[xs.length + 1]? = s[0]? := by
    rw [List.getElem?_cons_succ, List.getElem?_append_right (le_refl _), Nat.sub_self]
  have hera : (hh :: (xs ++ s)).eraseIdx (xs.length + 1) = hh :: (xs ++ s.eraseIdx 0) := by
    rw [List.eraseIdx_cons_succ, List.eraseIdx_append_of_length_le (le_refl _), Nat.sub_self]
  cases s with
  | nil => simp [rollOps, xrunOps, xstep, stepOp, hnum] at h
  | cons u rest =>
    simp only [rollOps, xrunOps, xstep, stepOp, hnum, hget, hera, Option.map_some,
      Option.bind_some, List.getElem?_cons_zero, List.eraseIdx_cons_zero] at h
    by_cases hc : hh = E.hash160 u
    · simp only [hc, if_true, Option.map_some, Option.bind_some, Option.some.injEq] at h
      exact ⟨u, rest, rfl, hc.symm, h.symm⟩
    · simp [hc] at h

/-- **The schedules in the order of `gate_lock.py`, from any stack.** The statement of
`sched_from_any`. It needs the number of limits, and one more, to be below 2^31, so that the
number in front of `OP_ROLL` comes back from its encoding. -/
theorem schedR_from_any (E : Env n Ty) (t : Tree (Bytes × List ℕ)) (k : ℕ)
    (hk : ∀ a ∈ t.items, a.2.length = k) (hk31 : k + 1 < 2 ^ 31) (off : ℕ) (st st' : XState)
    (h : xrun E (schedProgR t k) off st = some st') :
    ∃ a ∈ t.items, ∃ sels u rest, st.stack = sels ++ u :: rest ∧ E.hash160 u = a.1 ∧
      st' = ⟨rest, a.2.map E.ofNum ++ st.alt, st.sep⟩ := by
  unfold schedProgR at h
  rw [xrun_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, sels, rest0, hstack, hrun⟩ := tree_run E schedCodeR t off st st1 h1
  have hmem : p.2 ∈ t.items := by
    rw [← Tree.leaves_items schedCodeR t off]
    exact List.mem_map_of_mem hp
  rw [run_schedCodeR] at hrun
  obtain rfl := Option.some.inj hrun
  rw [xrun_opsProg, xrunOps_append] at h2
  have hlen : k = ((p.2.2.map E.ofNum).reverse).length := by simp [hk p.2 hmem]
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  rw [hlen] at h3 h4
  obtain ⟨u, rest, rfl, hu, rfl⟩ := roll_from_any E _ _ _ _ _ st2 (by rw [← hlen]; exact hk31) h3
  rw [run_toAlts, List.reverse_reverse] at h4
  obtain rfl := Option.some.inj h4
  exact ⟨p.2, hmem, sels, u, rest, hstack, hu, rfl⟩

/-! ### The lock -/

/-- A lock: a block of schedules with the number of limits of each, or none; its gates; the bytes
that do nothing; and the fresh key. `roll` says that the block of schedules is in the order of
`gate_lock.py` (`schedProgR`), and not in the order of the first model (`schedProg`). -/
structure XLock where
  sched : Option (Tree (Bytes × List ℕ) × ℕ)
  gates : List XGate
  pad : Pad
  fresh : Bytes
  roll : Bool := false

def XLock.head (L : XLock) : Prog :=
  match L.sched with
  | none => .done
  | some (t, k) => if L.roll then schedProgR t k else schedProg t k

/-- The script of a lock. -/
def XLock.prog (L : XLock) : Prog :=
  L.head ++ (gatesProg L.gates ++ opsProg ((tailOps L.pad L.fresh).map XOp.base))

/-- The bytes of a lock. -/
def XLock.bytes (L : XLock) : Bytes := L.prog.bytes

def XLock.Valid (L : XLock) : Prop :=
  (∀ g ∈ L.gates, g.Valid) ∧
    (match L.sched with
    | none => True
    | some (t, k) => ∀ a ∈ t.items, a.2.length = k) ∧
    (L.roll = true → ∀ t k, L.sched = some (t, k) → k + 1 < 2 ^ 31)

/-- The lock accepts a witness stack: the script, run from its first byte with an empty alt stack,
leaves exactly one true item. A check that runs before any separator takes the script code from
the first byte. -/
def XLockAccepts (E : Env n Ty) (L : XLock) (stack : List Bytes) : Prop :=
  ∃ x alt sep, xrun E L.prog 0 ⟨stack, [], 0⟩ = some ⟨[x], alt, sep⟩ ∧ E.truthy x = true

/-- The schedule that ran, with the item shown for it, and the alt stack that it leaves. -/
def SchedOK (E : Env n Ty) :
    Option (Tree (Bytes × List ℕ) × ℕ) → Option ((Bytes × List ℕ) × Bytes) → List Bytes → Prop
  | none, none, alt0 => alt0 = []
  | some (t, _), some (a, u), alt0 => a ∈ t.items ∧ E.hash160 u = a.1 ∧ alt0 = a.2.map E.ofNum
  | _, _, _ => False

theorem tail_from_any (E : Env n Ty) (pad : Pad) (fresh : Bytes) (s : List Bytes) (sep : ℕ)
    (x : Bytes) (sep' : ℕ) (hrun : run E (tailOps pad fresh) ⟨s, sep⟩ = some ⟨[x], sep'⟩)
    (hx : E.truthy x = true) : ∃ last, s = [last] ∧ CheckSig E sep last fresh := by
  unfold tailOps at hrun
  rw [run_append, run_pad, Option.bind_some] at hrun
  match s, hrun with
  | [], hrun => simp [run, stepOp] at hrun
  | last :: rest, hrun =>
    simp only [run, stepOp, Option.bind_some, Option.some.injEq, State.mk.injEq,
      List.cons.injEq] at hrun
    obtain ⟨⟨hval, rfl⟩, -⟩ := hrun
    refine ⟨last, rfl, ?_⟩
    by_contra hc
    rw [if_neg hc] at hval
    rw [← hval, E.truthy_zero] at hx
    exact absurd hx (by simp)

/-- **The lock, from any witness.** If the lock accepts a witness stack, whatever it holds: the
block of schedules, where there is one, ran one branch for which the witness showed an item with
that branch's hash; the gates went through from the stack that was left, with that branch's limits
on the alt stack; one item was left, and it verifies under the fresh key for the script code from
the last separator that ran. -/
theorem xlock_sound (E : Env n Ty) (L : XLock) (hL : L.Valid) (stack : List Bytes)
    (hacc : XLockAccepts E L stack) :
    ∃ sc pre s0 alt0 rs last alt' sep', stack = pre ++ s0 ∧ SchedOK E L.sched sc alt0 ∧
      XGatesRun E L.head.bytes.length L.gates ⟨s0, alt0, 0⟩ rs ⟨[last], alt', sep'⟩ ∧
      CheckSig E sep' last L.fresh := by
  obtain ⟨x, alt, sep, hrun, hx⟩ := hacc
  unfold XLock.prog at hrun
  rw [xrun_append] at hrun
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp hrun
  rw [xrun_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  rw [xrun_opsProg, xrunOps_base] at h4
  obtain ⟨s5, hs5, h5⟩ := Option.map_eq_some_iff.mp h4
  obtain ⟨s5stack, s5sep⟩ := s5
  simp only [XState.mk.injEq] at h5
  obtain ⟨rfl, halt, rfl⟩ := h5
  obtain ⟨last, hlast, hcheck⟩ := tail_from_any E L.pad L.fresh st2.stack st2.sep x _ hs5 hx
  have hsched : ∃ sc pre alt0, stack = pre ++ st1.stack ∧ SchedOK E L.sched sc alt0 ∧
      st1 = ⟨st1.stack, alt0, 0⟩ := by
    unfold XLock.head at h1
    cases hs : L.sched with
    | none =>
      rw [hs] at h1
      simp only [xrun, Option.some.injEq] at h1
      subst h1
      exact ⟨none, [], [], rfl, rfl, rfl⟩
    | some tk =>
      obtain ⟨t, k⟩ := tk
      rw [hs] at h1
      have hk : ∀ a ∈ t.items, a.2.length = k := by
        have := hL.2.1
        rw [hs] at this
        exact this
      have hany : ∃ a ∈ t.items, ∃ sels u rest, stack = sels ++ u :: rest ∧ E.hash160 u = a.1 ∧
          st1 = ⟨rest, a.2.map E.ofNum ++ [], 0⟩ := by
        cases hr : L.roll with
        | false =>
          rw [hr] at h1
          exact sched_from_any E t k hk 0 _ st1 h1
        | true =>
          rw [hr] at h1
          exact schedR_from_any E t k hk (hL.2.2 hr t k hs) 0 _ st1 h1
      obtain ⟨a, ha, sels, u, rest, hstack, hu, rfl⟩ := hany
      exact ⟨some (a, u), sels ++ [u], a.2.map E.ofNum, by simpa using hstack, ⟨ha, hu, by simp⟩,
        by simp⟩
  obtain ⟨sc, pre, alt0, hstack, hsc, hst1⟩ := hsched
  simp only [Nat.zero_add] at h3
  obtain ⟨rs, hgates⟩ := xgates_sound E L.gates _ st1 st2 hL.1 h3
  rw [hst1] at hgates
  have hst2 : st2 = ⟨[last], st2.alt, st2.sep⟩ := by rw [← hlast]
  rw [hst2] at hgates
  exact ⟨sc, pre, st1.stack, alt0, rs, last, st2.alt, st2.sep, hstack, hsc, hgates, hcheck⟩

/-! ### The limits that the gates read -/

/-- The limits that gates took from the alt stack, in the order of the gates. -/
def altCaps : List XGate → List XRead → List ℕ
  | g :: gs, r :: rs => if g.cap.fromAlt then r.cap :: altCaps gs rs else altCaps gs rs
  | _, _ => []

omit [Fact n.Prime] in
/-- What a gate that does not read from the alt stack leaves of it, and what one that does takes
from it. -/
theorem CapRead.alt_step {E : Env n Ty} {src : CapSrc} {alt alt' : List Bytes} {c : ℕ}
    (h : CapRead E src alt alt' c) :
    (src.fromAlt = false ∧ alt' = alt) ∨
      (src.fromAlt = true ∧ ∃ a, alt = a :: alt' ∧ E.numOf a = some c) := by
  cases src with
  | fixed c0 => exact Or.inl ⟨rfl, h.2⟩
  | fixedEq c0 => exact Or.inl ⟨rfl, h.2⟩
  | plain c0 => exact Or.inl ⟨rfl, h.2⟩
  | alt => exact Or.inr ⟨rfl, h⟩
  | altEq => exact Or.inr ⟨rfl, h⟩

/-- A gate with a limit that is a constant read that constant. -/
theorem XGateOK.const_cap {E : Env n Ty} {g : XGate} {off sep0 : ℕ} {alt alt' : List Bytes}
    {r : XRead} (h : XGateOK E g off sep0 alt alt' r) {c0 : ℕ} (hc : g.cap.const = some c0) :
    r.cap = c0 := by
  have hread := h.2.2.1
  cases hcap : g.cap with
  | fixed c1 =>
    rw [hcap] at hread hc
    simp only [CapSrc.const, Option.some.injEq] at hc
    rw [hread.1, hc]
  | fixedEq c1 =>
    rw [hcap] at hread hc
    simp only [CapSrc.const, Option.some.injEq] at hc
    rw [hread.1, hc]
  | plain c1 =>
    rw [hcap] at hread hc
    simp only [CapSrc.const, Option.some.injEq] at hc
    rw [hread.1, hc]
  | alt => rw [hcap] at hc; simp [CapSrc.const] at hc
  | altEq => rw [hcap] at hc; simp [CapSrc.const] at hc

/-- **The limits come from the schedule.** When the alt stack holds exactly the limits `cs` of a
schedule at the start of the gates, all below 2^31, the limits that the gates read from it are the
first limits of `cs`, in order. -/
theorem XGatesRun.altRead {E : Env n Ty} {off : ℕ} {gs : List XGate} {st st' : XState}
    {rs : List XRead} (h : XGatesRun E off gs st rs st') :
    ∀ (cs : List ℕ), st.alt = cs.map E.ofNum → (∀ c ∈ cs, c < 2 ^ 31) → altCaps gs rs <+: cs := by
  induction h with
  | nil off st => intro cs _ _; simp [altCaps]
  | @cons off g gs st st' r rs pre post rest alt1 _ hok _ ih =>
    intro cs halt hlt
    rcases hok.2.2.1.alt_step with ⟨hf, hsame⟩ | ⟨hf, a, ha, hnum⟩
    · simp only [altCaps, hf, Bool.false_eq_true, if_false]
      exact ih cs (by rw [hsame, halt]) hlt
    · simp only [altCaps, hf, if_true]
      match cs, halt, hlt with
      | [], halt, _ => rw [halt] at ha; simp at ha
      | c :: cs', halt, hlt =>
        rw [halt] at ha
        simp only [List.map_cons, List.cons.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        rw [E.numOf_ofNum c (hlt c List.mem_cons_self)] at hnum
        obtain rfl := Option.some.inj hnum
        exact List.cons_prefix_cons.mpr ⟨rfl,
          ih cs' rfl (fun c' hc' => hlt c' (List.mem_cons_of_mem _ hc'))⟩

/-- The gates that take their limit from the alt stack. -/
def altGates (gs : List XGate) : ℕ := (gs.filter fun g => g.cap.fromAlt).length

theorem XGatesRun.altCaps_length {E : Env n Ty} {off : ℕ} {gs : List XGate} {st st' : XState}
    {rs : List XRead} (h : XGatesRun E off gs st rs st') :
    (altCaps gs rs).length = altGates gs := by
  induction h with
  | nil off st => rfl
  | @cons off g gs st st' r rs pre post rest alt1 _ _ _ ih =>
    cases hc : g.cap.fromAlt with
    | false => simpa [altCaps, altGates, hc] using ih
    | true => simpa [altCaps, altGates, hc] using ih

/-- Every limit that a gate read from the alt stack is a limit that the `T` of some gate
meets. -/
theorem XGatesRun.altCaps_met {E : Env n Ty} {off : ℕ} {gs : List XGate} {st st' : XState}
    {rs : List XRead} (h : XGatesRun E off gs st rs st') :
    ∀ c ∈ altCaps gs rs, ∃ r ∈ rs, r.w.T.length ≤ c := by
  induction h with
  | nil off st => intro c hc; simp [altCaps] at hc
  | @cons off g gs st st' r rs pre post rest alt1 _ hok _ ih =>
    intro c hc
    cases hcap : g.cap.fromAlt with
    | false =>
      simp only [altCaps, hcap, Bool.false_eq_true, if_false] at hc
      obtain ⟨r', hr', hle⟩ := ih c hc
      exact ⟨r', List.mem_cons_of_mem _ hr', hle⟩
    | true =>
      simp only [altCaps, hcap, if_true, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨r, List.mem_cons_self, hok.2.2.2.1⟩
      · obtain ⟨r', hr', hle⟩ := ih c hc
        exact ⟨r', List.mem_cons_of_mem _ hr', hle⟩

end Gate
