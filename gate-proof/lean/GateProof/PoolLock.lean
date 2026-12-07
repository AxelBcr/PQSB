/-
The gate lock with one pool of commitments for all gates: `gate-private-choices.md` §4k, as
`multisig/research/scripts/gate_pool.py` builds it.

    <P commitments>
    for each gate:   <d> OP_ROLL <left - 1> OP_MIN OP_ROLL       the commitment, taken out of the pool
                     <d'> OP_PICK OP_HASH160 OP_EQUALVERIFY      against that gate's opening
    OP_2DROP ...                                                 the P - g commitments that are left
    the g gates: no table, an exact length, a separator between two gates
    <key> OP_CHECKSIG

* `poolPick_from_any`: one pick, from a stack that starts with a pool of `m` entries. The index is
  a number, it is clamped to `m - 1`, so the entry that is taken is an entry of the pool, and the
  opening at the depth the script names hashes to it. The pool is then that entry shorter.
* `poolPicks_from_any`: all picks. The entries taken and the entries left are, together, the pool.
* `pgate_sound`, `pgates_sound`: a gate without a table, and the gates in a row.
* `poollock_sound`: **the lock, from any witness.** If the lock accepts a witness stack, whatever
  it holds, the stack is an index for each gate, then `B`, `H`, `A`, `T` for each gate, then one
  last item. The hashes of the gates' openings, in the order of the gates, together with some
  rest, are a rearrangement of the script's pool. So each opening hashes to a commitment of the
  pool, and no entry of the pool serves two gates. Every gate's `T` has exactly its length and
  its four checks hold from its two places. The last item verifies under the fresh key.
* `poollock_used_nodup`: if the commitments of the pool are all different, the gates' openings
  have `g` different hashes.
* `PGatesRun.places`, `poollock_codes`: the places at which the script code starts for the `2g`
  digests increase strictly from 0, so the `2g` script codes are pairwise different byte strings.
* `pool_cases`: **a party with one spend.** The pool's commitments are the hashes of committed
  openings, all different, and a spend showed `g` of them. Then an accepted witness shows a byte
  string that is no committed opening and has the hash of one, or a committed opening that was
  not shown, or its `g` openings are the `g` shown ones in some order, each at one gate, and
  every gate is in the counted event for the opening it got.
-/
import GateProof.XLock
import GateProof.XCases

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### One pick -/

/-- `<m> OP_ROLL <m - 1> OP_MIN OP_ROLL <d> OP_PICK OP_HASH160 OP_EQUALVERIFY`. -/
def poolPick (m d : ℕ) : List Op :=
  [Op.num m, Op.roll] ++ ([Op.num (m - 1), Op.min, Op.roll] ++
    [Op.num d, Op.pick, Op.hash160, Op.equalVerify])

theorem fetch_from_any (E : Env n Ty) (m : ℕ) (hm : m < 2 ^ 31) (s : List Bytes) (sep : ℕ)
    (st' : State) (h : run E [Op.num m, Op.roll] ⟨s, sep⟩ = some st') :
    ∃ a, s[m]? = some a ∧ st' = ⟨a :: s.eraseIdx m, sep⟩ := by
  have hn := E.numOf_ofNum m hm
  cases hs : s[m]? with
  | none => simp [run, stepOp, hn, hs] at h
  | some a =>
    simp only [run, stepOp, hn, hs, Option.bind_some, Option.map_some, Option.some.injEq] at h
    exact ⟨a, rfl, h.symm⟩

theorem clampRoll_from_any (E : Env n Ty) (m : ℕ) (hm : m < 2 ^ 31) (a : Bytes) (s : List Bytes)
    (sep : ℕ) (st' : State)
    (h : run E [Op.num (m - 1), Op.min, Op.roll] ⟨a :: s, sep⟩ = some st') :
    ∃ ka c, E.numOf a = some ka ∧ s[Nat.min ka (m - 1)]? = some c ∧
      st' = ⟨c :: s.eraseIdx (Nat.min ka (m - 1)), sep⟩ := by
  have hn := E.numOf_ofNum (m - 1) (by omega)
  cases hka : E.numOf a with
  | none => simp [run, stepOp, hn, hka] at h
  | some ka =>
    have hle : Nat.min ka (m - 1) ≤ m - 1 := Nat.min_le_right ka (m - 1)
    have hmin := E.numOf_ofNum (Nat.min ka (m - 1)) (by omega)
    cases hc : s[Nat.min ka (m - 1)]? with
    | none => simp [run, stepOp, hn, hka, hmin, hc] at h
    | some c =>
      simp only [run, stepOp, hn, hka, hmin, hc, Option.bind_some, Option.map_some,
        Option.some.injEq] at h
      exact ⟨ka, c, rfl, hc, h.symm⟩

theorem test_from_any (E : Env n Ty) (d : ℕ) (hd : d < 2 ^ 31) (c : Bytes) (s : List Bytes)
    (sep : ℕ) (st' : State)
    (h : run E [Op.num d, Op.pick, Op.hash160, Op.equalVerify] ⟨c :: s, sep⟩ = some st') :
    ∃ H, (c :: s)[d]? = some H ∧ E.hash160 H = c ∧ st' = ⟨s, sep⟩ := by
  have hn := E.numOf_ofNum d hd
  cases hH : (c :: s)[d]? with
  | none => simp [run, stepOp, hn, hH] at h
  | some H =>
    simp only [run, stepOp, hn, hH, Option.bind_some, Option.map_some] at h
    by_cases hc : c = E.hash160 H
    · rw [if_pos hc] at h
      exact ⟨H, rfl, hc.symm, (Option.some.inj h).symm⟩
    · rw [if_neg hc] at h
      exact absurd h (by simp)

/-- **One pick, from any stack that starts with a pool of `m` entries.** Under the pool lies the
index, a number `ka`. The entry at `min ka (m - 1)` is taken out of the pool: an index can name
no item below the pool. The item at depth `d`, counted with the entry on top, hashes to the
entry. -/
theorem poolPick_from_any (E : Env n Ty) (m d : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) (hd : d < 2 ^ 31)
    (pool rest : List Bytes) (hlen : pool.length = m) (sep : ℕ) (st' : State)
    (h : run E (poolPick m d) ⟨pool ++ rest, sep⟩ = some st') :
    ∃ a rest' ka j c H, rest = a :: rest' ∧ E.numOf a = some ka ∧ j = Nat.min ka (m - 1) ∧
      j < m ∧ pool[j]? = some c ∧ rest'[d - m]? = some H ∧ E.hash160 H = c ∧
      st' = ⟨pool.eraseIdx j ++ rest', sep⟩ := by
  unfold poolPick at h
  rw [run_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, rfl⟩ := fetch_from_any E m (by omega) _ sep st1 h1
  rw [run_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨ka, c, hka, hc, rfl⟩ := clampRoll_from_any E m (by omega) a _ sep st2 h3
  obtain ⟨H, hH, hhash, rfl⟩ := test_from_any E d hd c _ sep st' h4
  have hrest : ∃ rest', rest = a :: rest' := by
    cases rest with
    | nil =>
      rw [List.append_nil, List.getElem?_eq_none (by omega)] at ha
      exact absurd ha (by simp)
    | cons a' rest' =>
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self] at ha
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      exact ⟨rest', by rw [ha]⟩
  obtain ⟨rest', rfl⟩ := hrest
  have herase : (pool ++ a :: rest').eraseIdx m = pool ++ rest' := by
    rw [List.eraseIdx_append_of_length_le (by omega), hlen, Nat.sub_self]
    rfl
  rw [herase] at hc hH ⊢
  have hle : Nat.min ka (m - 1) ≤ m - 1 := Nat.min_le_right ka (m - 1)
  have hjm : Nat.min ka (m - 1) < m := by omega
  have hc' : pool[Nat.min ka (m - 1)]? = some c := by
    rwa [List.getElem?_append_left (by omega)] at hc
  have herase2 : (pool ++ rest').eraseIdx (Nat.min ka (m - 1)) =
      pool.eraseIdx (Nat.min ka (m - 1)) ++ rest' :=
    List.eraseIdx_append_of_lt_length (by omega) _
  rw [herase2] at hH ⊢
  have hlen2 : (c :: pool.eraseIdx (Nat.min ka (m - 1))).length = m := by
    rw [List.length_cons, List.length_eraseIdx, if_pos (by omega)]
    omega
  have hH' : rest'[d - m]? = some H := by
    rw [← List.cons_append, List.getElem?_append_right (by omega), hlen2] at hH
    exact hH
  exact ⟨a, rest', ka, _, c, H, rfl, hka, rfl, hjm, hc', hH', hhash, rfl⟩

/-! ### All picks -/

/-- `r` picks, the first from a pool of `m` with its opening at depth `d`. Each pick leaves the
pool one entry shorter and the next opening two items deeper. -/
def poolPicks : ℕ → ℕ → ℕ → List Op
  | _, _, 0 => []
  | m, d, r + 1 => poolPick m d ++ poolPicks (m - 1) (d + 2) r

/-- **All picks, from any stack that starts with the pool.** The entries that were taken, in
order, and the entries that are left are together a rearrangement of the pool. The stack under
the pool held an index for each pick, and the item that pick `i` tests, at place
`(d - m) + 4 i + 1` under the pool, hashes to the entry that pick `i` took. -/
theorem poolPicks_from_any (E : Env n Ty) :
    ∀ (r m d : ℕ) (pool rest : List Bytes) (sep : ℕ) (st' : State),
      pool.length = m → r ≤ m → m ≤ d → d + 2 * r < 2 ^ 31 →
      run E (poolPicks m d r) ⟨pool ++ rest, sep⟩ = some st' →
      ∃ taken left, taken.length = r ∧ (taken ++ left).Perm pool ∧ r ≤ rest.length ∧
        (∀ i, i < r → ∃ H, rest[(d - m) + 4 * i + 1]? = some H ∧
          taken[i]? = some (E.hash160 H)) ∧
        st' = ⟨left ++ rest.drop r, sep⟩
  | 0, m, d, pool, rest, sep, st', _, _, _, _, h => by
    simp only [poolPicks, run, Option.some.injEq] at h
    subst h
    exact ⟨[], pool, rfl, by simp, by simp, by simp, by simp⟩
  | r + 1, m, d, pool, rest, sep, st', hlen, hr, hmd, hd, h => by
    simp only [poolPicks] at h
    rw [run_append] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, rest', ka, j, c, H, rfl, -, -, hjm, hc, hH, hhash, rfl⟩ :=
      poolPick_from_any E m d (by omega) hmd (by omega) pool rest hlen sep st1 h1
    have hlen' : (pool.eraseIdx j).length = m - 1 := by
      rw [List.length_eraseIdx, if_pos (by omega)]
      omega
    obtain ⟨taken, left, htl, hperm, hrl, hall, rfl⟩ :=
      poolPicks_from_any E r (m - 1) (d + 2) (pool.eraseIdx j) rest' sep st' hlen' (by omega)
        (by omega) (by omega) h2
    have hj' : j < pool.length := by omega
    have hcj : pool[j] = c := by
      have := List.getElem?_eq_getElem hj'
      rw [hc] at this
      exact (Option.some.inj this).symm
    have hp : (c :: pool.eraseIdx j).Perm pool := by
      rw [← hcj]
      exact List.getElem_cons_eraseIdx_perm hj'
    refine ⟨c :: taken, left, by simp [htl], (List.Perm.cons c hperm).trans hp,
      by simp only [List.length_cons]; omega, ?_, by simp⟩
    intro i hi
    cases i with
    | zero => exact ⟨H, by simpa using hH, by simp [hhash]⟩
    | succ i =>
      obtain ⟨H', hH', ht⟩ := hall i (by omega)
      refine ⟨H', ?_, by simpa using ht⟩
      have e : (d - m) + 4 * (i + 1) + 1 = ((d + 2 - (m - 1)) + 4 * i + 1) + 1 := by omega
      rw [e, List.getElem?_cons_succ]
      exact hH'

/-! ### A gate without a table -/

/-- The two checks with the exact length inside the second, the separator, and the last two
checks. -/
def pcore (cap : ℕ) : Prog :=
  opsProg (frontOps (.fixedEq cap)) ++ (Prog.sep .done ++ opsProg (checksTightY.map XOp.base))

/-- A gate of the pool lock: whether a separator stands in front of it, and the length it asks
of `T`. -/
structure PGate where
  first : Bool
  cap : ℕ

def PGate.prog (g : PGate) : Prog := if g.first then .sep (pcore g.cap) else pcore g.cap

/-- Where the script code starts for a gate's first two checks: after its separator, or where it
started before. -/
def PGate.posX (g : PGate) (off sep0 : ℕ) : ℕ := if g.first then off + 1 else sep0

/-- Where it starts for the last two checks: after the gate's second separator. -/
def PGate.posY (g : PGate) (off : ℕ) : ℕ :=
  (if g.first then off + 1 else off) + (opsProg (frontOps (.fixedEq g.cap))).bytes.length + 1

/-- What a run read at a gate. -/
structure PRead where
  B : Bytes
  H : Bytes
  A : Bytes
  T : Bytes
  posX : ℕ
  posY : ℕ

/-- What a gate asks: `T` has exactly the gate's length, the first two checks hold for the script
code from the gate's first place, and the last two from its second. -/
def PGateOK (E : Env n Ty) (g : PGate) (off sep0 : ℕ) (r : PRead) : Prop :=
  r.posX = g.posX off sep0 ∧ r.posY = g.posY off ∧ r.T.length = g.cap ∧
  (CheckSig E r.posX r.H r.A ∧ CheckSig E r.posX r.T r.B) ∧
  (CheckSig E r.posY r.H r.B ∧ CheckSig E r.posY r.T r.A)

theorem pcore_sound (E : Env n Ty) (cap : ℕ) (hcap : cap < 2 ^ 31) (off : ℕ) (s alt : List Bytes)
    (sep : ℕ) (st' : XState) (h : xrun E (pcore cap) off ⟨s, alt, sep⟩ = some st') :
    ∃ B H A T rest, s = B :: H :: A :: T :: rest ∧ T.length = cap ∧
      (CheckSig E sep H A ∧ CheckSig E sep T B) ∧
      (CheckSig E (off + (opsProg (frontOps (.fixedEq cap))).bytes.length + 1) H B ∧
        CheckSig E (off + (opsProg (frontOps (.fixedEq cap))).bytes.length + 1) T A) ∧
      st' = ⟨rest, alt, off + (opsProg (frontOps (.fixedEq cap))).bytes.length + 1⟩ := by
  unfold pcore at h
  rw [xrun_append, xrun_opsProg] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨B, H, A, T, rest, alt', c, rfl, hread, -, hex, c1, c2, rfl⟩ :=
    front_from_any E (.fixedEq cap) (fun c0 hc0 => by
      simp only [CapSrc.const, Option.some.injEq] at hc0; omega) s alt sep st1 h1
  obtain ⟨rfl, rfl⟩ : c = cap ∧ alt' = alt := hread
  have hT : T.length = c := hex trivial
  rw [xrun_append] at h2
  simp only [xrun, Option.bind_some, Prog.bytes, List.length_cons, List.length_nil] at h2
  rw [xrun_opsProg, xrunOps_base] at h2
  obtain ⟨s5, hs5, rfl⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨c34, rfl⟩ := final_from_any E B H A T rest _ s5 hs5
  exact ⟨B, H, A, T, rest, rfl, hT, ⟨c1, c2⟩, c34, rfl⟩

/-- **A gate without a table, from any stack.** -/
theorem pgate_sound (E : Env n Ty) (g : PGate) (hcap : g.cap < 2 ^ 31) (off : ℕ) (st st' : XState)
    (h : xrun E g.prog off st = some st') :
    ∃ r rest, st.stack = r.B :: r.H :: r.A :: r.T :: rest ∧ PGateOK E g off st.sep r ∧
      st' = ⟨rest, st.alt, r.posY⟩ := by
  unfold PGate.prog at h
  cases hf : g.first with
  | false =>
    rw [hf] at h
    simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨B, H, A, T, rest, hs, hT, c12, c34, rfl⟩ := pcore_sound E g.cap hcap off _ _ _ st' h
    exact ⟨⟨B, H, A, T, st.sep, g.posY off⟩, rest, hs,
      ⟨by simp [PGate.posX, hf], rfl, hT, c12, by simpa [PGate.posY, hf] using c34⟩,
      by simp [PGate.posY, hf]⟩
  | true =>
    rw [hf] at h
    simp only [if_true, xrun] at h
    obtain ⟨B, H, A, T, rest, hs, hT, c12, c34, rfl⟩ :=
      pcore_sound E g.cap hcap (off + 1) _ _ _ st' h
    exact ⟨⟨B, H, A, T, off + 1, g.posY off⟩, rest, hs,
      ⟨by simp [PGate.posX, hf], rfl, hT, c12, by simpa [PGate.posY, hf] using c34⟩,
      by simp [PGate.posY, hf]⟩

/-! ### Gates in a row -/

def pgatesProg : List PGate → Prog
  | [] => .done
  | g :: gs => g.prog ++ pgatesProg gs

/-- The gates went through, the first starting at byte `off` with the script code from `sep0`:
what each gate read, and where the script code starts at the end. -/
inductive PGatesRun (E : Env n Ty) : ℕ → ℕ → List PGate → List PRead → ℕ → Prop
  | nil (off sep0 : ℕ) : PGatesRun E off sep0 [] [] sep0
  | cons {off sep0 : ℕ} {g : PGate} {gs : List PGate} {r : PRead} {rs : List PRead} {sepEnd : ℕ} :
      PGateOK E g off sep0 r → PGatesRun E (off + g.prog.bytes.length) r.posY gs rs sepEnd →
      PGatesRun E off sep0 (g :: gs) (r :: rs) sepEnd

/-- The items of the gates as they lie on the stack, the first gate's on top. -/
def flat (rs : List PRead) : List Bytes := rs.flatMap fun r => [r.B, r.H, r.A, r.T]

theorem pgates_sound (E : Env n Ty) :
    ∀ (gs : List PGate) (off : ℕ) (st st' : XState), (∀ g ∈ gs, g.cap < 2 ^ 31) →
      xrun E (pgatesProg gs) off st = some st' →
      ∃ rs rest, st.stack = flat rs ++ rest ∧ PGatesRun E off st.sep gs rs st'.sep ∧
        st' = ⟨rest, st.alt, st'.sep⟩
  | [], off, st, st', _, h => by
    simp only [pgatesProg, xrun, Option.some.injEq] at h
    subst h
    exact ⟨[], st.stack, rfl, PGatesRun.nil off st.sep, rfl⟩
  | g :: gs, off, st, st', hv, h => by
    simp only [pgatesProg] at h
    rw [xrun_append] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, rest1, hstack, hok, rfl⟩ := pgate_sound E g (hv g List.mem_cons_self) off st st1 h1
    obtain ⟨rs, rest, hstack2, hrun, hst'⟩ := pgates_sound E gs _ _ st'
      (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg')) h2
    simp only at hstack2 hrun hst'
    exact ⟨r :: rs, rest, by rw [hstack, hstack2]; simp [flat], PGatesRun.cons hok hrun, hst'⟩

theorem PGatesRun.length {E : Env n Ty} {off sep0 : ℕ} {gs : List PGate} {rs : List PRead}
    {sepEnd : ℕ} (h : PGatesRun E off sep0 gs rs sepEnd) : rs.length = gs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem flat_H : ∀ (rs : List PRead) (i : ℕ) (r : PRead) (t : List Bytes), rs[i]? = some r →
    (flat rs ++ t)[4 * i + 1]? = some r.H
  | [], i, r, t, h => by simp at h
  | r0 :: rs, 0, r, t, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [flat]
  | r0 :: rs, i + 1, r, t, h => by
    have e : 4 * (i + 1) + 1 = (4 * i + 1) + 1 + 1 + 1 + 1 := by omega
    have ih := flat_H rs i r t (by simpa using h)
    rw [e]
    simpa [flat] using ih

/-! ### The lock -/

/-- The lock: its pool in the order in which the script pushes it, so that the last entry is on
top; its gates; and the fresh key. -/
structure PoolLock where
  pool : List Bytes
  gates : List PGate
  fresh : Bytes

/-- The pushes, the picks and the drops. -/
def PoolLock.prefixOps (L : PoolLock) : List Op :=
  L.pool.map Op.push ++ (poolPicks L.pool.length (L.pool.length + L.gates.length) L.gates.length ++
    dropOps (L.pool.length - L.gates.length))

/-- The script of the lock. -/
def PoolLock.prog (L : PoolLock) : Prog :=
  opsProg (L.prefixOps.map XOp.base) ++
    (pgatesProg L.gates ++ opsProg ((tailOps Pad.none L.fresh).map XOp.base))

def PoolLock.bytes (L : PoolLock) : Bytes := L.prog.bytes

/-- The byte at which the first gate starts. -/
def PoolLock.gatesOff (L : PoolLock) : ℕ := (opsProg (L.prefixOps.map XOp.base)).bytes.length

/-- There are at most as many gates as commitments, and the numbers of the script are below
2^31. -/
def PoolLock.Valid (L : PoolLock) : Prop :=
  L.gates.length ≤ L.pool.length ∧ L.pool.length + 3 * L.gates.length < 2 ^ 31 ∧
    ∀ g ∈ L.gates, g.cap < 2 ^ 31

/-- The lock accepts a witness stack: the script, run from its first byte, leaves exactly one true
item. -/
def PoolLockAccepts (E : Env n Ty) (L : PoolLock) (stack : List Bytes) : Prop :=
  ∃ x alt sep, xrun E L.prog 0 ⟨stack, [], 0⟩ = some ⟨[x], alt, sep⟩ ∧ E.truthy x = true

/-- **The lock, from any witness.** -/
theorem poollock_sound (E : Env n Ty) (L : PoolLock) (hL : L.Valid) (w : List Bytes)
    (hacc : PoolLockAccepts E L w) :
    ∃ idx left rs last sepEnd, w = idx ++ (flat rs ++ [last]) ∧ idx.length = L.gates.length ∧
      ((rs.map fun r => E.hash160 r.H) ++ left).Perm L.pool ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh := by
  obtain ⟨hgP, hnum, hcaps⟩ := hL
  obtain ⟨x, alt, sep, hrun, hx⟩ := hacc
  unfold PoolLock.prog at hrun
  rw [xrun_append, xrun_opsProg, xrunOps_base] at hrun
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨s1, hs1, rfl⟩ := Option.map_eq_some_iff.mp h1
  -- the pushes, the picks, the drops
  unfold PoolLock.prefixOps at hs1
  rw [run_append, run_pushes, Option.bind_some, run_append] at hs1
  obtain ⟨s2, hp, hd⟩ := Option.bind_eq_some_iff.mp hs1
  obtain ⟨taken, left, htl, hperm, hwl, hall, rfl⟩ :=
    poolPicks_from_any E L.gates.length L.pool.length (L.pool.length + L.gates.length)
      L.pool.reverse w 0 s2 (by simp) hgP (by omega) (by omega) hp
  have hleft : left.length = L.pool.length - L.gates.length := by
    have := hperm.length_eq
    simp only [List.length_append, List.length_reverse] at this
    omega
  rw [← hleft, run_dropOps] at hd
  obtain rfl := Option.some.inj hd
  -- the gates and the end
  rw [xrun_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨rs, rest, hstack, hgates, hst2⟩ := pgates_sound E L.gates _ _ st2 hcaps h3
  simp only [Nat.zero_add] at hstack hgates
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
  have hlen := hgates.length
  -- the hashes of the openings are the entries that were taken
  have htaken : taken = rs.map fun r => E.hash160 r.H := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < L.gates.length
    · obtain ⟨H, hH, ht⟩ := hall i hi
      have hri : i < rs.length := by omega
      have hr := List.getElem?_eq_getElem hri
      have hflat := flat_H rs i rs[i] [last] hr
      rw [← hstack, List.getElem?_drop] at hflat
      have e : L.pool.length + L.gates.length - L.pool.length + 4 * i + 1 =
          L.gates.length + (4 * i + 1) := by omega
      rw [e, hflat] at hH
      obtain rfl := Option.some.inj hH
      rw [ht, List.getElem?_map, hr]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  refine ⟨w.take L.gates.length, left, rs, last, st2.sep, ?_, by simp; omega, ?_, hgates, hcheck⟩
  · rw [← hstack, List.take_append_drop]
  · rw [← htaken]
    exact hperm.trans (List.reverse_perm _)

omit [Fact n.Prime] in
/-- **Different entries.** If the commitments of the pool are all different, the openings of the
gates have different hashes: no commitment serves two gates. -/
theorem poollock_used_nodup (E : Env n Ty) {L : PoolLock} {rs : List PRead} {left : List Bytes}
    (hperm : ((rs.map fun r => E.hash160 r.H) ++ left).Perm L.pool) (hnodup : L.pool.Nodup) :
    (rs.map fun r => E.hash160 r.H).Nodup :=
  (List.sublist_append_left _ _).nodup (hperm.nodup_iff.mpr hnodup)

/-! ### The places of the digests -/

/-- The two places of every gate, in the order of the script. -/
def placesOf (rs : List PRead) : List ℕ := rs.flatMap fun r => [r.posX, r.posY]

theorem pcore_len (cap : ℕ) :
    (pcore cap).bytes.length = (opsProg (frontOps (.fixedEq cap))).bytes.length + 3 := by
  simp [pcore, Prog.bytes_append, Prog.bytes, opsProg_bytes, checksTightY, XOp.bytes, Op.bytes]

/-- **The places increase.** When every gate has a separator in front, the places at which the
script code starts for the gates' digests increase strictly, all lie after the byte at which the
first gate starts, and none lies after the last gate. -/
theorem PGatesRun.places {E : Env n Ty} {off sep0 : ℕ} {gs : List PGate} {rs : List PRead}
    {sepEnd : ℕ} (h : PGatesRun E off sep0 gs rs sepEnd) (hfirst : ∀ g ∈ gs, g.first = true) :
    (placesOf rs).Pairwise (· < ·) ∧
      ∀ p ∈ placesOf rs, off < p ∧ p ≤ off + (pgatesProg gs).bytes.length := by
  induction h with
  | nil => simp [placesOf]
  | @cons off sep0 g gs r rs sepEnd hok _ ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun g' hg' => hfirst g' (List.mem_cons_of_mem _ hg'))
    have hf := hfirst g List.mem_cons_self
    obtain ⟨hx, hy, -⟩ := hok
    have hglen : g.prog.bytes.length = (opsProg (frontOps (.fixedEq g.cap))).bytes.length + 4 := by
      simp [PGate.prog, hf, Prog.bytes, pcore_len]
    simp only [PGate.posX, hf, if_true] at hx
    simp only [PGate.posY, hf, if_true] at hy
    have hlen : (pgatesProg (g :: gs)).bytes.length =
        g.prog.bytes.length + (pgatesProg gs).bytes.length := by
      simp [pgatesProg, Prog.bytes_append]
    refine ⟨?_, ?_⟩
    · simp only [placesOf, List.flatMap_cons, List.cons_append, List.nil_append,
        List.pairwise_cons]
      refine ⟨?_, ?_, ih1⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · omega
        · have := (ih2 p hp).1
          omega
      · intro p hp
        have := (ih2 p hp).1
        omega
    · intro p hp
      simp only [placesOf, List.flatMap_cons, List.cons_append, List.nil_append,
        List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · omega
      · omega
      · have := ih2 p hp
        omega

/-- Two different places of a script give two different script codes. -/
theorem codes_ne {b : Bytes} {p q : ℕ} (hpq : p < q) (hq : q ≤ b.length) : b.drop p ≠ b.drop q := by
  intro h
  have := congrArg List.length h
  simp only [List.length_drop] at this
  omega

/-- **The script codes of the lock are different byte strings.** The first gate has no separator
in front, so its first digest takes in the whole script, and every later gate has one. Then the
`2g` places of an accepted run increase strictly from 0 and lie inside the script, and the `2g`
script codes, the script from each place on, are pairwise different. -/
theorem poollock_codes (E : Env n Ty) (L : PoolLock) {g1 : PGate} {gs : List PGate}
    (hg : L.gates = g1 :: gs) (h1 : g1.first = false) (hrest : ∀ g ∈ gs, g.first = true)
    {rs : List PRead} {sepEnd : ℕ} (hrun : PGatesRun E L.gatesOff 0 L.gates rs sepEnd) :
    (placesOf rs).Pairwise (· < ·) ∧ (∀ p ∈ placesOf rs, p ≤ L.bytes.length) ∧
      ((placesOf rs).map fun p => L.bytes.drop p).Pairwise (· ≠ ·) := by
  have hlenL : L.bytes.length = L.gatesOff + ((pgatesProg L.gates).bytes.length +
      (opsProg ((tailOps Pad.none L.fresh).map XOp.base)).bytes.length) := by
    simp [PoolLock.bytes, PoolLock.prog, PoolLock.gatesOff, Prog.bytes_append]
  have key : (placesOf rs).Pairwise (· < ·) ∧ ∀ p ∈ placesOf rs, p ≤ L.bytes.length := by
    rw [hg] at hrun hlenL
    cases hrun with
    | @cons _ _ _ _ r rs' _ hok hrun' =>
      obtain ⟨hx, hy, -⟩ := hok
      obtain ⟨ih1, ih2⟩ := hrun'.places hrest
      have hglen : g1.prog.bytes.length =
          (opsProg (frontOps (.fixedEq g1.cap))).bytes.length + 3 := by
        simp [PGate.prog, h1, pcore_len]
      simp only [PGate.posX, h1, Bool.false_eq_true, if_false] at hx
      simp only [PGate.posY, h1, Bool.false_eq_true, if_false] at hy
      have hlen : (pgatesProg (g1 :: gs)).bytes.length =
          g1.prog.bytes.length + (pgatesProg gs).bytes.length := by
        simp [pgatesProg, Prog.bytes_append]
      refine ⟨?_, ?_⟩
      · simp only [placesOf, List.flatMap_cons, List.cons_append, List.nil_append,
          List.pairwise_cons]
        refine ⟨?_, ?_, ih1⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · omega
          · have := (ih2 p hp).1
            omega
        · intro p hp
          have := (ih2 p hp).1
          omega
      · intro p hp
        simp only [placesOf, List.flatMap_cons, List.cons_append, List.nil_append,
          List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · omega
        · omega
        · have := ih2 p hp
          omega
  refine ⟨key.1, key.2, List.pairwise_map.mpr (key.1.imp_of_mem ?_)⟩
  intro a b _ hb hab
  exact codes_ne hab (key.2 b hb)

/-! ### A party with one spend -/

/-- **A party with one spend.** `opens` are the committed openings: every commitment of the pool
is the hash of one, and every one is a signature, with first number `r0 O` and type `τ0 O`. The
commitments are all different. `shown` are the openings that one spend showed, as many as there
are gates. An accepted witness is then in one of three cases.

1. Some gate shows a byte string that is not a committed opening and has the hash of one.
2. Some gate shows a committed opening that was not shown.
3. The openings of the gates are the shown openings in some order, each at one gate, and every
   gate is in the counted event for the opening it got: some signature of at most the gate's
   length, of some type, with some keys, passes the four checks for the digests of the script's
   bytes from the gate's two places. -/
theorem pool_cases (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (L : PoolLock) (hL : L.Valid)
    (hdig : ∀ pos τ, E.digest pos τ = dig (L.bytes.drop pos) τ)
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    (opens shown : List Bytes) (r0 : Bytes → ZMod n) (τ0 : Bytes → Ty)
    (hentries : ∀ c ∈ L.pool, ∃ O ∈ opens, c = E.hash160 O)
    (hparse : ∀ O ∈ opens, ∃ s0, E.parseSig O = some (r0 O, s0, τ0 O))
    (hnodup : L.pool.Nodup) (hshown : shown.length = L.gates.length)
    (w : List Bytes) (hacc : PoolLockAccepts E L w) :
    ∃ rs sepEnd, PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧
      ((∃ r ∈ rs, ∃ O ∈ opens, HashEvent E O r.H) ∨
       (∃ r ∈ rs, r.H ∈ opens ∧ r.H ∉ shown) ∨
       ((rs.map PRead.H).Perm shown ∧
        List.Forall₂ (fun (g : PGate) (r : PRead) =>
          InEvent E dig g.cap (r0 r.H) (τ0 r.H) (L.bytes.drop r.posX) (L.bytes.drop r.posY) r.H)
          L.gates rs)) := by
  obtain ⟨idx, left, rs, last, sepEnd, -, -, hperm, hgates, -⟩ := poollock_sound E L hL w hacc
  refine ⟨rs, sepEnd, hgates, ?_⟩
  by_cases h3 : ∃ r ∈ rs, r.H ∉ opens
  · obtain ⟨r, hr, hno⟩ := h3
    have hmem : E.hash160 r.H ∈ L.pool :=
      hperm.subset (List.mem_append_left _ (List.mem_map_of_mem hr))
    obtain ⟨O, hO, hc⟩ := hentries _ hmem
    exact Or.inl ⟨r, hr, O, hO, fun h => hno (h ▸ hO), hc⟩
  push_neg at h3
  by_cases h2 : ∃ r ∈ rs, r.H ∉ shown
  · obtain ⟨r, hr, hno⟩ := h2
    exact Or.inr (Or.inl ⟨r, hr, h3 r hr, hno⟩)
  push_neg at h2
  refine Or.inr (Or.inr ⟨?_, ?_⟩)
  · have hnd : (rs.map PRead.H).Nodup := by
      have := poollock_used_nodup E hperm hnodup
      have e : (rs.map fun r => E.hash160 r.H) = (rs.map PRead.H).map E.hash160 := by
        simp [List.map_map]
      rw [e] at this
      exact List.Nodup.of_map _ this
    have hsub : rs.map PRead.H ⊆ shown := by
      intro H hH
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hH
      exact h2 r hr
    exact (List.subperm_of_subset hnd hsub).perm_of_length_le
      (by rw [List.length_map, hgates.length, hshown])
  · have cs := checkSig_code E dig L.bytes hdig
    have key : ∀ {off sep0 : ℕ} {gs : List PGate} {rs' : List PRead} {e : ℕ},
        PGatesRun E off sep0 gs rs' e → (∀ r ∈ rs', r.H ∈ opens) →
        List.Forall₂ (fun (g : PGate) (r : PRead) =>
          InEvent E dig g.cap (r0 r.H) (τ0 r.H) (L.bytes.drop r.posX) (L.bytes.drop r.posY) r.H)
          gs rs' := by
      intro off sep0 gs rs' e hrun
      induction hrun with
      | nil => intro _; exact List.Forall₂.nil
      | @cons off sep0 g gs r rs' e hok _ ih =>
        intro hall
        obtain ⟨-, -, hT, ⟨c1, c2⟩, ⟨c3, c4⟩⟩ := hok
        rw [cs] at c1 c2 c3 c4
        obtain ⟨s0, hp⟩ := hparse r.H (hall r List.mem_cons_self)
        exact List.Forall₂.cons (inEvent_of_checks E dig hp hlen hT.le c1 c2 c3 c4)
          (ih (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')))
    exact key hgates h3

end Gate
