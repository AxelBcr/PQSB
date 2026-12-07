/-
The lock with one pool of commitments, with the pool in two banks and with clamps left out:
`gate-private-choices.md` §4k, "A pool with two banks, and seven clamps less".

    OP_IF <one bank> OP_ELSE <the other bank> OP_ENDIF
    <the common commitments>
    the picks, the drops and the gates of `PoolLock.lean`
    <key> OP_CHECKSIG

No separator stands in either arm, so both arms give the same digests. In the second layout only
the last pick keeps `<left - 1> OP_MIN`.

* `poolPickU_from_any`: a pick without the clamp. Its index names an entry of the pool, or an
  item below the pool, which is then taken out while the pool keeps its length.
* `poolPicksU_from_any`: **the clamps that were left out are not needed, if a commitment is not a
  number.** After a pick below the pool the pool is one entry longer than the script counts. The
  next pick fetches its index from the depth the script counts, and gets a commitment. Whether
  that pick has a clamp or not, its next instruction reads the item as a number and fails. The
  last pick has its clamp, so no pick can go below the pool and be the last. The hypothesis is
  that no commitment of the pool reads as a number: Bitcoin Core reads a number from at most four
  bytes, and a commitment has 20.
* `bpoollock_sound`: the lock from any witness. The top item chooses the bank. The rest is as in
  `poollock_sound`, for the pool that is the chosen bank and the common commitments.
* `pool_cases_core`, `bpool_cases`: the three cases for a party with one spend.
* `codes_of_run`: the script codes of the gates' digests are pairwise different byte strings.
* `bpool_pool_from_any`: either arm leaves its bank and then the common commitments as the pool.
  `PGatesRun.places_unique`, `bpool_codes_same`, `bpoollock_codes`: the script codes are the same
  byte strings in both arms, and pairwise different. `bpool_other_bank`: an opening of the bank
  that did not run has no hash in the pool.
-/
import GateProof.PoolLock

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### A pick without the clamp -/

/-- `<m> OP_ROLL OP_ROLL <d> OP_PICK OP_HASH160 OP_EQUALVERIFY`. -/
def poolPickU (m d : ℕ) : List Op :=
  [Op.num m, Op.roll] ++ ([Op.roll] ++ [Op.num d, Op.pick, Op.hash160, Op.equalVerify])

theorem plainRoll_from_any (E : Env n Ty) (a : Bytes) (s : List Bytes) (sep : ℕ) (st' : State)
    (h : run E [Op.roll] ⟨a :: s, sep⟩ = some st') :
    ∃ ka c, E.numOf a = some ka ∧ s[ka]? = some c ∧ st' = ⟨c :: s.eraseIdx ka, sep⟩ := by
  cases hka : E.numOf a with
  | none => simp [run, stepOp, hka] at h
  | some ka =>
    cases hc : s[ka]? with
    | none => simp [run, stepOp, hka, hc] at h
    | some c =>
      simp only [run, stepOp, hka, hc, Option.bind_some, Option.map_some, Option.some.injEq] at h
      exact ⟨ka, c, rfl, hc, h.symm⟩

/-- **A pick without the clamp, from any stack that starts with a pool of `m` entries.** The
index is a number `ka`. If it is below `m`, the pick is the pick with a clamp. If not, an item
from under the pool was taken out, and the pool is still there, whole. -/
theorem poolPickU_from_any (E : Env n Ty) (m d : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) (hd : d < 2 ^ 31)
    (pool rest : List Bytes) (hlen : pool.length = m) (sep : ℕ) (st' : State)
    (h : run E (poolPickU m d) ⟨pool ++ rest, sep⟩ = some st') :
    ∃ a rest' ka, rest = a :: rest' ∧ E.numOf a = some ka ∧
      ((ka < m ∧ ∃ c H, pool[ka]? = some c ∧ rest'[d - m]? = some H ∧ E.hash160 H = c ∧
          st' = ⟨pool.eraseIdx ka ++ rest', sep⟩) ∨
       (m ≤ ka ∧ ∃ rest'', st' = ⟨pool ++ rest'', sep⟩)) := by
  unfold poolPickU at h
  rw [run_append] at h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, rfl⟩ := fetch_from_any E m (by omega) _ sep st1 h1
  rw [run_append] at h2
  obtain ⟨st2, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨ka, c, hka, hc, rfl⟩ := plainRoll_from_any E a _ sep st2 h3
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
  refine ⟨a, rest', ka, rfl, hka, ?_⟩
  by_cases hk : ka < m
  · left
    have hc' : pool[ka]? = some c := by rwa [List.getElem?_append_left (by omega)] at hc
    have herase2 : (pool ++ rest').eraseIdx ka = pool.eraseIdx ka ++ rest' :=
      List.eraseIdx_append_of_lt_length (by omega) _
    rw [herase2] at hH ⊢
    have hlen2 : (c :: pool.eraseIdx ka).length = m := by
      rw [List.length_cons, List.length_eraseIdx, if_pos (by omega)]
      omega
    have hH' : rest'[d - m]? = some H := by
      rw [← List.cons_append, List.getElem?_append_right (by omega), hlen2] at hH
      exact hH
    exact ⟨hk, c, H, hc', hH', hhash, rfl⟩
  · right
    refine ⟨by omega, rest'.eraseIdx (ka - m), ?_⟩
    rw [List.eraseIdx_append_of_length_le (by omega), hlen]

/-- A pick whose index is an item that is no number fails. -/
theorem poolPick_none (E : Env n Ty) (m d : ℕ) (hm : m < 2 ^ 31) (s : List Bytes) (sep : ℕ)
    (c : Bytes) (hc : s[m]? = some c) (hnum : E.numOf c = none) :
    run E (poolPick m d) ⟨s, sep⟩ = none := by
  cases hrun : run E (poolPick m d) ⟨s, sep⟩ with
  | none => rfl
  | some st' =>
    exfalso
    unfold poolPick at hrun
    rw [run_append] at hrun
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨a, ha, rfl⟩ := fetch_from_any E m hm _ sep st1 h1
    rw [hc] at ha
    obtain rfl := Option.some.inj ha
    rw [run_append] at h2
    obtain ⟨st2, h3, -⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨ka, c', hka, -, -⟩ := clampRoll_from_any E m hm c _ sep st2 h3
    rw [hnum] at hka
    exact absurd hka (by simp)

theorem poolPickU_none (E : Env n Ty) (m d : ℕ) (hm : m < 2 ^ 31) (s : List Bytes) (sep : ℕ)
    (c : Bytes) (hc : s[m]? = some c) (hnum : E.numOf c = none) :
    run E (poolPickU m d) ⟨s, sep⟩ = none := by
  cases hrun : run E (poolPickU m d) ⟨s, sep⟩ with
  | none => rfl
  | some st' =>
    exfalso
    unfold poolPickU at hrun
    rw [run_append] at hrun
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨a, ha, rfl⟩ := fetch_from_any E m hm _ sep st1 h1
    rw [hc] at ha
    obtain rfl := Option.some.inj ha
    rw [run_append] at h2
    obtain ⟨st2, h3, -⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨ka, c', hka, -, -⟩ := plainRoll_from_any E c _ sep st2 h3
    rw [hnum] at hka
    exact absurd hka (by simp)

/-! ### All picks, only the last with its clamp -/

/-- `r` picks. The last has the clamp, the others have none. -/
def poolPicksU : ℕ → ℕ → ℕ → List Op
  | _, _, 0 => []
  | m, d, 1 => poolPick m d
  | m, d, r + 2 => poolPickU m d ++ poolPicksU (m - 1) (d + 2) (r + 1)

theorem poolPicksU_none (E : Env n Ty) (r m d : ℕ) (hm : m < 2 ^ 31) (s : List Bytes) (sep : ℕ)
    (c : Bytes) (hc : s[m]? = some c) (hnum : E.numOf c = none) :
    run E (poolPicksU m d (r + 1)) ⟨s, sep⟩ = none := by
  cases r with
  | zero => exact poolPick_none E m d hm s sep c hc hnum
  | succ r =>
    simp only [poolPicksU]
    rw [run_append, poolPickU_none E m d hm s sep c hc hnum]
    rfl

/-- **All picks, the clamp at the last only, from any stack that starts with the pool.** The
statement of `poolPicks_from_any`, under the hypothesis that no commitment of the pool reads as a
number. -/
theorem poolPicksU_from_any (E : Env n Ty) :
    ∀ (r m d : ℕ) (pool rest : List Bytes) (sep : ℕ) (st' : State),
      (∀ c ∈ pool, E.numOf c = none) →
      pool.length = m → r ≤ m → m ≤ d → d + 2 * r < 2 ^ 31 →
      run E (poolPicksU m d r) ⟨pool ++ rest, sep⟩ = some st' →
      ∃ taken left, taken.length = r ∧ (taken ++ left).Perm pool ∧ r ≤ rest.length ∧
        (∀ i, i < r → ∃ H, rest[(d - m) + 4 * i + 1]? = some H ∧
          taken[i]? = some (E.hash160 H)) ∧
        st' = ⟨left ++ rest.drop r, sep⟩
  | 0, m, d, pool, rest, sep, st', _, _, _, _, _, h => by
    simp only [poolPicksU, run, Option.some.injEq] at h
    subst h
    exact ⟨[], pool, rfl, by simp, by simp, by simp, by simp⟩
  | 1, m, d, pool, rest, sep, st', _, hlen, hr, hmd, hd, h => by
    have e : poolPicksU m d 1 = poolPicks m d 1 := by simp [poolPicksU, poolPicks]
    rw [e] at h
    exact poolPicks_from_any E 1 m d pool rest sep st' hlen hr hmd hd h
  | r + 2, m, d, pool, rest, sep, st', hnum, hlen, hr, hmd, hd, h => by
    simp only [poolPicksU] at h
    rw [run_append] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, rest', ka, rfl, -, hcase⟩ :=
      poolPickU_from_any E m d (by omega) hmd (by omega) pool rest hlen sep st1 h1
    rcases hcase with ⟨hjm, c, H, hc, hH, hhash, rfl⟩ | ⟨-, rest'', rfl⟩
    · have hlen' : (pool.eraseIdx ka).length = m - 1 := by
        rw [List.length_eraseIdx, if_pos (by omega)]
        omega
      obtain ⟨taken, left, htl, hperm, hrl, hall, rfl⟩ :=
        poolPicksU_from_any E (r + 1) (m - 1) (d + 2) (pool.eraseIdx ka) rest' sep st'
          (fun c' hc' => hnum c' (List.mem_of_mem_eraseIdx hc')) hlen' (by omega) (by omega)
          (by omega) h2
      have hj' : ka < pool.length := by omega
      have hcj : pool[ka] = c := by
        have := List.getElem?_eq_getElem hj'
        rw [hc] at this
        exact (Option.some.inj this).symm
      have hp : (c :: pool.eraseIdx ka).Perm pool := by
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
    · -- a pick below the pool: the next pick reads a commitment as its index and fails
      exfalso
      have hlast : m - 1 < pool.length := by omega
      have hget : (pool ++ rest'')[m - 1]? = some pool[m - 1] := by
        rw [List.getElem?_append_left hlast, List.getElem?_eq_getElem hlast]
      rw [poolPicksU_none E r (m - 1) (d + 2) (by omega) _ sep _ hget
        (hnum _ (List.getElem_mem hlast))] at h2
      exact absurd h2 (by simp)

/-! ### The cases, for any pool -/

/-- The three cases of `pool_cases`, from what a run gives: the hashes of the gates' openings
with some rest are a rearrangement of a pool whose entries are the hashes of committed openings,
all different. -/
theorem pool_cases_core (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (script : Bytes)
    (hdig : ∀ pos τ, E.digest pos τ = dig (script.drop pos) τ)
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    (pool opens shown : List Bytes) (r0 : Bytes → ZMod n) (τ0 : Bytes → Ty)
    (hentries : ∀ c ∈ pool, ∃ O ∈ opens, c = E.hash160 O)
    (hparse : ∀ O ∈ opens, ∃ s0, E.parseSig O = some (r0 O, s0, τ0 O))
    (hnodup : pool.Nodup) {off sepEnd : ℕ} {gates : List PGate} {rs : List PRead}
    {left : List Bytes} (hshown : shown.length = gates.length)
    (hperm : ((rs.map fun r => E.hash160 r.H) ++ left).Perm pool)
    (hgates : PGatesRun E off 0 gates rs sepEnd) :
    (∃ r ∈ rs, ∃ O ∈ opens, HashEvent E O r.H) ∨
    (∃ r ∈ rs, r.H ∈ opens ∧ r.H ∉ shown) ∨
    ((rs.map PRead.H).Perm shown ∧
      List.Forall₂ (fun (g : PGate) (r : PRead) =>
        InEvent E dig g.cap (r0 r.H) (τ0 r.H) (script.drop r.posX) (script.drop r.posY) r.H)
        gates rs) := by
  by_cases h3 : ∃ r ∈ rs, r.H ∉ opens
  · obtain ⟨r, hr, hno⟩ := h3
    have hmem : E.hash160 r.H ∈ pool :=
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
      have := (List.sublist_append_left (rs.map fun r => E.hash160 r.H) left).nodup
        (hperm.nodup_iff.mpr hnodup)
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
  · have cs := checkSig_code E dig script hdig
    have key : ∀ {off sep0 : ℕ} {gs : List PGate} {rs' : List PRead} {e : ℕ},
        PGatesRun E off sep0 gs rs' e → (∀ r ∈ rs', r.H ∈ opens) →
        List.Forall₂ (fun (g : PGate) (r : PRead) =>
          InEvent E dig g.cap (r0 r.H) (τ0 r.H) (script.drop r.posX) (script.drop r.posY) r.H)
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

/-- **The script codes are different byte strings,** for gates that start at byte `off` of a
script `b`, the first without a separator in front and every later one with one. -/
theorem codes_of_run (E : Env n Ty) (b : Bytes) {off : ℕ} {g1 : PGate} {gs : List PGate}
    (h1 : g1.first = false) (hrest : ∀ g ∈ gs, g.first = true)
    (hfit : off + (pgatesProg (g1 :: gs)).bytes.length ≤ b.length)
    {rs : List PRead} {sepEnd : ℕ} (hrun : PGatesRun E off 0 (g1 :: gs) rs sepEnd) :
    (placesOf rs).Pairwise (· < ·) ∧ (∀ p ∈ placesOf rs, p ≤ b.length) ∧
      ((placesOf rs).map fun p => b.drop p).Pairwise (· ≠ ·) := by
  have key : (placesOf rs).Pairwise (· < ·) ∧ ∀ p ∈ placesOf rs, p ≤ b.length := by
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
  intro a c _ hc hac
  exact codes_ne hac (key.2 c hc)

/-! ### The lock with two banks -/

/-- The lock: the bank that a true item chooses, the other bank, the common commitments, each in
the order in which the script pushes it; whether only the last pick has its clamp; the gates; and
the fresh key. -/
structure BPoolLock where
  hi : List Bytes
  lo : List Bytes
  common : List Bytes
  fewClamps : Bool
  gates : List PGate
  fresh : Bytes

/-- The pool that the script has on the stack for a choice of the bank, in the order in which it
pushes it. -/
def BPoolLock.active (L : BPoolLock) (b : Bool) : List Bytes :=
  (if b then L.hi else L.lo) ++ L.common

/-- The number of commitments on the stack. -/
def BPoolLock.size (L : BPoolLock) : ℕ := L.hi.length + L.common.length

/-- The picks: all with a clamp, or only the last. -/
def BPoolLock.picks (L : BPoolLock) : List Op :=
  if L.fewClamps then poolPicksU L.size (L.size + L.gates.length) L.gates.length
  else poolPicks L.size (L.size + L.gates.length) L.gates.length

/-- The common commitments, the picks and the drops. -/
def BPoolLock.bodyOps (L : BPoolLock) : List Op :=
  L.common.map Op.push ++ (L.picks ++ dropOps (L.size - L.gates.length))

/-- The two banks behind `OP_IF`. -/
def BPoolLock.banks (L : BPoolLock) : Prog := .ite (bankCode L.hi) (bankCode L.lo) .done

/-- The script of the lock. -/
def BPoolLock.prog (L : BPoolLock) : Prog :=
  L.banks ++ (opsProg (L.bodyOps.map XOp.base) ++
    (pgatesProg L.gates ++ opsProg ((tailOps Pad.none L.fresh).map XOp.base)))

def BPoolLock.bytes (L : BPoolLock) : Bytes := L.prog.bytes

/-- The byte at which the first gate starts. -/
def BPoolLock.gatesOff (L : BPoolLock) : ℕ :=
  L.banks.bytes.length + (opsProg (L.bodyOps.map XOp.base)).bytes.length

/-- The two banks have as many commitments, there are at most as many gates as commitments on the
stack, and the numbers of the script are below 2^31. -/
def BPoolLock.Valid (L : BPoolLock) : Prop :=
  L.lo.length = L.hi.length ∧ L.gates.length ≤ L.size ∧ L.size + 3 * L.gates.length < 2 ^ 31 ∧
    ∀ g ∈ L.gates, g.cap < 2 ^ 31

def BPoolLockAccepts (E : Env n Ty) (L : BPoolLock) (stack : List Bytes) : Prop :=
  ∃ x alt sep, xrun E L.prog 0 ⟨stack, [], 0⟩ = some ⟨[x], alt, sep⟩ ∧ E.truthy x = true

/-- **The lock with two banks, from any witness.** If the lock accepts a witness stack, its top
item chooses a bank, and the rest is an index for each gate, the gates' items and one last item.
The hashes of the gates' openings with some rest are a rearrangement of the chosen bank and the
common commitments. Every gate's conditions hold and the last item verifies under the fresh key.
`hnum` is needed only where clamps were left out: no commitment reads as a number. -/
theorem bpoollock_sound (E : Env n Ty) (L : BPoolLock) (hL : L.Valid)
    (hnum : L.fewClamps = true → ∀ c ∈ L.hi ++ L.lo ++ L.common, E.numOf c = none)
    (w : List Bytes) (hacc : BPoolLockAccepts E L w) :
    ∃ sel w' idx left rs last sepEnd, w = sel :: w' ∧ w' = idx ++ (flat rs ++ [last]) ∧
      idx.length = L.gates.length ∧
      ((rs.map fun r => E.hash160 r.H) ++ left).Perm (L.active (E.truthy sel)) ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh := by
  obtain ⟨hlohi, hgP, hnumb, hcaps⟩ := hL
  obtain ⟨x, alt, sep, hrun, hx⟩ := hacc
  unfold BPoolLock.prog at hrun
  rw [xrun_append] at hrun
  obtain ⟨st0, h0, hrest⟩ := Option.bind_eq_some_iff.mp hrun
  -- the banks
  cases w with
  | nil => simp [BPoolLock.banks, xrun] at h0
  | cons sel w' =>
    have hst0 : st0 = ⟨(if E.truthy sel then L.hi else L.lo).reverse ++ w', [], 0⟩ := by
      simp only [BPoolLock.banks, xrun, run_bankCode] at h0
      by_cases hs : E.truthy sel
      · simpa [hs] using h0.symm
      · simpa [hs] using h0.symm
    subst hst0
    have hbank : (if E.truthy sel then L.hi else L.lo).length = L.hi.length := by
      by_cases hs : E.truthy sel <;> simp [hs, hlohi]
    rw [xrun_append, xrun_opsProg, xrunOps_base] at hrest
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp hrest
    obtain ⟨s1, hs1, rfl⟩ := Option.map_eq_some_iff.mp h1
    unfold BPoolLock.bodyOps at hs1
    rw [run_append, run_pushes, Option.bind_some, run_append] at hs1
    obtain ⟨s2, hp, hd⟩ := Option.bind_eq_some_iff.mp hs1
    have hpool : L.common.reverse ++ ((if E.truthy sel then L.hi else L.lo).reverse ++ w') =
        (L.active (E.truthy sel)).reverse ++ w' := by
      simp [BPoolLock.active]
    rw [hpool] at hp
    have hplen : (L.active (E.truthy sel)).reverse.length = L.size := by
      simp [BPoolLock.active, BPoolLock.size, hbank]
      omega
    -- the picks, with or without the clamps
    have hpicks : ∃ taken left, taken.length = L.gates.length ∧
        (taken ++ left).Perm (L.active (E.truthy sel)).reverse ∧ L.gates.length ≤ w'.length ∧
        (∀ i, i < L.gates.length → ∃ H, w'[(L.size + L.gates.length - L.size) + 4 * i + 1]? =
          some H ∧ taken[i]? = some (E.hash160 H)) ∧
        s2 = ⟨left ++ w'.drop L.gates.length, 0⟩ := by
      unfold BPoolLock.picks at hp
      cases hf : L.fewClamps with
      | false =>
        rw [hf] at hp
        exact poolPicks_from_any E _ _ _ _ w' 0 s2 hplen hgP (by omega) (by omega) hp
      | true =>
        rw [hf] at hp
        refine poolPicksU_from_any E _ _ _ _ w' 0 s2 (fun c hc => hnum hf c ?_) hplen hgP
          (by omega) (by omega) hp
        rw [List.mem_reverse] at hc
        simp only [BPoolLock.active, List.mem_append] at hc ⊢
        rcases hc with hc | hc
        · by_cases hs : E.truthy sel
          · rw [if_pos hs] at hc; exact Or.inl (Or.inl hc)
          · rw [if_neg hs] at hc; exact Or.inl (Or.inr hc)
        · exact Or.inr hc
    obtain ⟨taken, left, htl, hperm, hwl, hall, rfl⟩ := hpicks
    have hleft : left.length = L.size - L.gates.length := by
      have := hperm.length_eq
      rw [hplen] at this
      simp only [List.length_append] at this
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
    have hrest' : rest = [last] := by
      rw [hst2] at hlast
      exact hlast
    subst hrest'
    have hlen := hgates.length
    have htaken : taken = rs.map fun r => E.hash160 r.H := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < L.gates.length
      · obtain ⟨H, hH, ht⟩ := hall i hi
        have hri : i < rs.length := by omega
        have hr := List.getElem?_eq_getElem hri
        have hflat := flat_H rs i rs[i] [last] hr
        rw [← hstack, List.getElem?_drop] at hflat
        have e : L.size + L.gates.length - L.size + 4 * i + 1 = L.gates.length + (4 * i + 1) := by
          omega
        rw [e, hflat] at hH
        obtain rfl := Option.some.inj hH
        rw [ht, List.getElem?_map, hr]
        rfl
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    refine ⟨sel, w', w'.take L.gates.length, left, rs, last, st2.sep, rfl, ?_, by simp; omega, ?_,
      ?_, hcheck⟩
    · rw [← hstack, List.take_append_drop]
    · rw [← htaken]
      exact hperm.trans (List.reverse_perm _)
    · exact hgates

/-- **A party with one spend, at the lock with two banks.** The three cases of `pool_cases`, for
the pool of the bank that the witness chose. Every commitment of the script is the hash of a
committed opening, and the commitments of each bank with the common ones are all different. -/
theorem bpool_cases (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (L : BPoolLock) (hL : L.Valid)
    (hnum : L.fewClamps = true → ∀ c ∈ L.hi ++ L.lo ++ L.common, E.numOf c = none)
    (hdig : ∀ pos τ, E.digest pos τ = dig (L.bytes.drop pos) τ)
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    (opens shown : List Bytes) (r0 : Bytes → ZMod n) (τ0 : Bytes → Ty)
    (hentries : ∀ b, ∀ c ∈ L.active b, ∃ O ∈ opens, c = E.hash160 O)
    (hparse : ∀ O ∈ opens, ∃ s0, E.parseSig O = some (r0 O, s0, τ0 O))
    (hnodup : ∀ b, (L.active b).Nodup) (hshown : shown.length = L.gates.length)
    (w : List Bytes) (hacc : BPoolLockAccepts E L w) :
    ∃ rs sepEnd, PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧
      ((∃ r ∈ rs, ∃ O ∈ opens, HashEvent E O r.H) ∨
       (∃ r ∈ rs, r.H ∈ opens ∧ r.H ∉ shown) ∨
       ((rs.map PRead.H).Perm shown ∧
        List.Forall₂ (fun (g : PGate) (r : PRead) =>
          InEvent E dig g.cap (r0 r.H) (τ0 r.H) (L.bytes.drop r.posX) (L.bytes.drop r.posY) r.H)
          L.gates rs)) := by
  obtain ⟨sel, w', idx, left, rs, last, sepEnd, -, -, -, hperm, hgates, -⟩ :=
    bpoollock_sound E L hL hnum w hacc
  exact ⟨rs, sepEnd, hgates, pool_cases_core E dig L.bytes hdig hlen _ opens shown r0 τ0
    (hentries _) hparse (hnodup _) hshown hperm hgates⟩

/-! ### What an arm leaves, what the other bank gives, and the script codes of both arms -/

/-- **Either arm leaves its bank and then the common commitments as the pool.** After the
`OP_IF .. OP_ELSE .. OP_ENDIF` and the pushes of the common commitments, from any stack: the top
item was the flag, and the stack is now the pool of the arm that the flag chose, the common
commitments on top, on what was under the flag. Nothing else changed. -/
theorem bpool_pool_from_any (E : Env n Ty) (L : BPoolLock) (off : ℕ) (w alt : List Bytes)
    (sep : ℕ) (st' : XState)
    (h : xrun E (L.banks ++ opsProg ((L.common.map Op.push).map XOp.base)) off ⟨w, alt, sep⟩ =
      some st') :
    ∃ sel w', w = sel :: w' ∧ st' = ⟨(L.active (E.truthy sel)).reverse ++ w', alt, sep⟩ := by
  rw [xrun_append] at h
  obtain ⟨st0, h0, h1⟩ := Option.bind_eq_some_iff.mp h
  cases w with
  | nil => simp [BPoolLock.banks, xrun] at h0
  | cons sel w' =>
    have hst0 : st0 = ⟨(if E.truthy sel then L.hi else L.lo).reverse ++ w', alt, sep⟩ := by
      simp only [BPoolLock.banks, xrun, run_bankCode] at h0
      by_cases hs : E.truthy sel
      · simpa [hs] using h0.symm
      · simpa [hs] using h0.symm
    subst hst0
    rw [xrun_opsProg, xrunOps_base, run_pushes] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    refine ⟨sel, w', rfl, ?_⟩
    rw [← h1]
    simp [BPoolLock.active]

/-- **The places of the digests are those of the script, not of the witness.** Two runs of the
same gates from the same byte, whatever the witnesses and the transactions were, take every
digest at the same place. -/
theorem PGatesRun.places_unique {E E' : Env n Ty} {off sep0 : ℕ} {gs : List PGate}
    {rs rs' : List PRead} {e e' : ℕ} (h : PGatesRun E off sep0 gs rs e)
    (h' : PGatesRun E' off sep0 gs rs' e') : placesOf rs = placesOf rs' ∧ e = e' := by
  induction h generalizing rs' e' with
  | nil =>
    cases h' with
    | nil => exact ⟨rfl, rfl⟩
  | @cons off sep0 g gs r rs e hok _ ih =>
    cases h' with
    | @cons _ _ _ _ r' rs'' _ hok' hrun' =>
      obtain ⟨hx, hy, -⟩ := hok
      obtain ⟨hx', hy', -⟩ := hok'
      have hyy : r.posY = r'.posY := by rw [hy, hy']
      rw [← hyy] at hrun'
      obtain ⟨ih1, ih2⟩ := ih hrun'
      refine ⟨?_, ih2⟩
      simp only [placesOf, List.flatMap_cons, List.cons_append, List.nil_append] at ih1 ⊢
      rw [hx, hx', hyy, ih1]

/-- **The script codes are the same byte strings in both arms.** Any two accepted runs of the
lock, through the same arm or through different arms, for the same or for different transactions,
take their digests over the same script codes. -/
theorem bpool_codes_same {E E' : Env n Ty} (L : BPoolLock) {rs rs' : List PRead} {e e' : ℕ}
    (h : PGatesRun E L.gatesOff 0 L.gates rs e) (h' : PGatesRun E' L.gatesOff 0 L.gates rs' e') :
    (placesOf rs).map (fun p => L.bytes.drop p) = (placesOf rs').map (fun p => L.bytes.drop p) := by
  rw [(h.places_unique h').1]

/-- **And they are pairwise different.** The first gate has no separator in front and every
later gate has one. -/
theorem bpoollock_codes (E : Env n Ty) (L : BPoolLock) {g1 : PGate} {gs : List PGate}
    (hg : L.gates = g1 :: gs) (h1 : g1.first = false) (hrest : ∀ g ∈ gs, g.first = true)
    {rs : List PRead} {sepEnd : ℕ} (hrun : PGatesRun E L.gatesOff 0 L.gates rs sepEnd) :
    (placesOf rs).Pairwise (· < ·) ∧ (∀ p ∈ placesOf rs, p ≤ L.bytes.length) ∧
      ((placesOf rs).map fun p => L.bytes.drop p).Pairwise (· ≠ ·) := by
  rw [hg] at hrun
  refine codes_of_run E L.bytes h1 hrest ?_ hrun
  have : L.bytes.length = L.gatesOff + ((pgatesProg L.gates).bytes.length +
      (opsProg ((tailOps Pad.none L.fresh).map XOp.base)).bytes.length) := by
    simp [BPoolLock.bytes, BPoolLock.prog, BPoolLock.gatesOff, Prog.bytes_append]
    omega
  rw [this, hg]
  omega

omit [Fact n.Prime] in
/-- With all commitments of the script different, a commitment of the pool of one arm is no
commitment of the other bank. -/
theorem BPoolLock.active_not_other (L : BPoolLock) (hnd : (L.hi ++ L.lo ++ L.common).Nodup)
    (b : Bool) : ∀ c ∈ L.active b, c ∉ (if b then L.lo else L.hi) := by
  rw [List.append_assoc, List.nodup_append] at hnd
  obtain ⟨-, hrest, hdisj⟩ := hnd
  rw [List.nodup_append] at hrest
  obtain ⟨-, -, hdisj2⟩ := hrest
  intro c hc hother
  cases b with
  | true =>
    simp only [BPoolLock.active, if_true, List.mem_append] at hc hother
    rcases hc with hc | hc
    · exact hdisj c hc c (List.mem_append_left _ hother) rfl
    · exact hdisj2 c hother c hc rfl
  | false =>
    simp only [BPoolLock.active, Bool.false_eq_true, if_false, List.mem_append] at hc hother
    rcases hc with hc | hc
    · exact hdisj c hother c (List.mem_append_left _ hc) rfl
    · exact hdisj c hother c (List.mem_append_right _ hc) rfl

/-- **What the other arm gives.** In an accepted run every gate's opening hashes to a commitment
of the pool of the arm that ran. If the commitments of the script are all different, no gate's
opening hashes to a commitment of the bank that did not run: an opening of that bank has no hash
in the pool, and cannot be used. -/
theorem bpool_other_bank (E : Env n Ty) (L : BPoolLock) (hL : L.Valid)
    (hnum : L.fewClamps = true → ∀ c ∈ L.hi ++ L.lo ++ L.common, E.numOf c = none)
    (hnd : (L.hi ++ L.lo ++ L.common).Nodup) (w : List Bytes) (hacc : BPoolLockAccepts E L w) :
    ∃ sel w' idx rs last, w = sel :: w' ∧ w' = idx ++ (flat rs ++ [last]) ∧
      ∀ r ∈ rs, E.hash160 r.H ∈ L.active (E.truthy sel) ∧
        E.hash160 r.H ∉ (if E.truthy sel then L.lo else L.hi) := by
  obtain ⟨sel, w', idx, left, rs, last, sepEnd, hw, hw', -, hperm, -, -⟩ :=
    bpoollock_sound E L hL hnum w hacc
  refine ⟨sel, w', idx, rs, last, hw, hw', fun r hr => ?_⟩
  have hmem : E.hash160 r.H ∈ L.active (E.truthy sel) :=
    hperm.subset (List.mem_append_left _ (List.mem_map_of_mem hr))
  exact ⟨hmem, L.active_not_other hnd _ _ hmem⟩

end Gate
