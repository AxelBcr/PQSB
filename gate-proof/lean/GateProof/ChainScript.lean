/-
The script of the chain.

A reader's form of the pool lock (§4k of `multisig/research/gate-private-choices.md`, 29 November
2026), as `gate_pool_lock.py` builds it with `chain=True`: no `OP_CODESEPARATOR` between gates, and
one inside each gate. In the model that is a list of gates of which none has a separator in front,
`PGate.first = false` for every gate.

`poollock_sound`, `bpoollock_sound`, `pool_cases`, `bpool_cases`, `bpool_other_bank` and
`bpool_codes_same` ask nothing of the separators in front of the gates. They hold for a chain as
they stand. What a chain changes is where the script code starts:

* `PGatesRun.chain_at`: gate `i` takes its first digest at place `i` of the list `chainPlaces`
  and its second at place `i + 1`. So the code hashed at the first two checks of gate `i + 1` is
  the code hashed at the last two checks of gate `i`.
* `PGatesRun.chain_places`, `chain_codes_of_run`: the `g + 1` places increase strictly, and the
  `g + 1` script codes are pairwise different byte strings.
* `poollock_chain_codes`, `bpoollock_chain_codes`, `cpoollock_chain_codes`: the same for the
  three locks. `bpool_chain_codes_same`: both arms of a lock with two banks take the same codes.
* `chain_case3`: in case 3 of the three `cases` theorems, gate `i` is in the counted event for
  the script codes `i` and `i + 1`.

The lock of ten gates has no banks and a clamp at the last pick only. `PoolLock` has every clamp,
and `BPoolLock` with two empty banks has an `OP_IF OP_ELSE OP_ENDIF` that the built script does
not have. `CPoolLock` is the lock without banks, with every clamp or with the last only.

* `cpoollock_sound`, `cpool_cases`: the counterparts of `poollock_sound` and `pool_cases`.
* `cpoollock_sound_long`: under `LongNumberContract`, as `bpoollock_sound_long`.
* `CPoolLock.prog_all`: with every clamp it is the script of `PoolLock`.
* `outOfPool_next_fails`: an index below the pool at a pick without a clamp ends the run at the
  next pick, whose index is then a commitment of the pool.
* `cpool_bytes_sound`, `cpool_bytes_chain`: a lock without banks given as bytes. If the parser
  reads the bytes as the script of a `CPoolLock`, every witness that they accept is as
  `cpoollock_sound` says. `ChainTen.lean` has the ten gates of the chain as such bytes.
-/
import GateProof.Contracts

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### The places of a chain -/

/-- The places of a chain: where the script code started before the first gate, then each gate's
second place. -/
def chainPlaces (sep0 : ℕ) (rs : List PRead) : List ℕ := sep0 :: rs.map PRead.posY

theorem chainPlaces_length (sep0 : ℕ) (rs : List PRead) :
    (chainPlaces sep0 rs).length = rs.length + 1 := by
  simp [chainPlaces]

/-- **Gate `i` takes places `i` and `i + 1`.** When no gate has a separator in front, the gate
that reads `r` as the `i`-th takes its first digest at entry `i` of `chainPlaces` and its second
at entry `i + 1`. The first place of a gate is the second place of the gate before. -/
theorem PGatesRun.chain_at {E : Env n Ty} {off sep0 : ℕ} {gs : List PGate} {rs : List PRead}
    {sepEnd : ℕ} (h : PGatesRun E off sep0 gs rs sepEnd) (hno : ∀ g ∈ gs, g.first = false) :
    ∀ (i : ℕ) (r : PRead), rs[i]? = some r →
      (chainPlaces sep0 rs)[i]? = some r.posX ∧ (chainPlaces sep0 rs)[i + 1]? = some r.posY := by
  induction h with
  | nil =>
    intro i r hr
    simp at hr
  | @cons off sep0 g gs r0 rs sepEnd hok _ ih =>
    have hf := hno g List.mem_cons_self
    obtain ⟨hx, -, -⟩ := hok
    simp only [PGate.posX, hf, Bool.false_eq_true, if_false] at hx
    intro i r hr
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr
      simp [chainPlaces, hx]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hr
      have := ih (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg')) i r hr
      simpa [chainPlaces] using this

/-- The first place of a gate is the second place of the gate before. -/
theorem PGatesRun.chain_shared {E : Env n Ty} {off sep0 : ℕ} {gs : List PGate} {rs : List PRead}
    {sepEnd : ℕ} (h : PGatesRun E off sep0 gs rs sepEnd) (hno : ∀ g ∈ gs, g.first = false)
    (i : ℕ) (r r' : PRead) (hr : rs[i]? = some r) (hr' : rs[i + 1]? = some r') :
    r'.posX = r.posY := by
  have h1 := (h.chain_at hno i r hr).2
  have h2 := (h.chain_at hno (i + 1) r' hr').1
  rw [h1] at h2
  exact (Option.some.inj h2).symm

/-- **The places of a chain increase.** When no gate has a separator in front, the second places
of the gates increase strictly, all lie after the byte at which the first gate starts, and none
lies after the last gate. -/
theorem PGatesRun.chain_places {E : Env n Ty} {off sep0 : ℕ} {gs : List PGate} {rs : List PRead}
    {sepEnd : ℕ} (h : PGatesRun E off sep0 gs rs sepEnd) (hno : ∀ g ∈ gs, g.first = false) :
    (rs.map PRead.posY).Pairwise (· < ·) ∧
      ∀ p ∈ rs.map PRead.posY, off < p ∧ p ≤ off + (pgatesProg gs).bytes.length := by
  induction h with
  | nil => simp
  | @cons off sep0 g gs r rs sepEnd hok _ ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    have hf := hno g List.mem_cons_self
    obtain ⟨-, hy, -⟩ := hok
    have hglen : g.prog.bytes.length = (opsProg (frontOps (.fixedEq g.cap))).bytes.length + 3 := by
      simp [PGate.prog, hf, pcore_len]
    simp only [PGate.posY, hf, Bool.false_eq_true, if_false] at hy
    have hlen : (pgatesProg (g :: gs)).bytes.length =
        g.prog.bytes.length + (pgatesProg gs).bytes.length := by
      simp [pgatesProg, Prog.bytes_append]
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih1⟩
      intro p hp
      have := (ih2 p hp).1
      omega
    · intro p hp
      simp only [List.map_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · omega
      · have := ih2 p hp
        omega

/-- **The script codes of a chain are different byte strings,** for gates that start at byte
`off` of a script `b`, none with a separator in front, the script code starting at byte 0 before
the first: the `g + 1` places increase strictly, lie inside the script, and the script from each
place on is a different byte string. -/
theorem chain_codes_of_run (E : Env n Ty) (b : Bytes) {off : ℕ} {gs : List PGate}
    (hno : ∀ g ∈ gs, g.first = false) (hfit : off + (pgatesProg gs).bytes.length ≤ b.length)
    {rs : List PRead} {sepEnd : ℕ} (hrun : PGatesRun E off 0 gs rs sepEnd) :
    (chainPlaces 0 rs).Pairwise (· < ·) ∧ (∀ p ∈ chainPlaces 0 rs, p ≤ b.length) ∧
      ((chainPlaces 0 rs).map fun p => b.drop p).Pairwise (· ≠ ·) := by
  obtain ⟨h1, h2⟩ := hrun.chain_places hno
  have key : (chainPlaces 0 rs).Pairwise (· < ·) ∧ ∀ p ∈ chainPlaces 0 rs, p ≤ b.length := by
    refine ⟨?_, ?_⟩
    · simp only [chainPlaces, List.pairwise_cons]
      refine ⟨fun p hp => ?_, h1⟩
      have := (h2 p hp).1
      omega
    · intro p hp
      simp only [chainPlaces, List.mem_cons] at hp
      rcases hp with rfl | hp
      · omega
      · have := (h2 p hp).2
        omega
  refine ⟨key.1, key.2, List.pairwise_map.mpr (key.1.imp_of_mem ?_)⟩
  intro a c _ hc hac
  exact codes_ne hac (key.2 c hc)

/-- **The places of a chain are those of the script, not of the witness.** Two runs of the same
gates from the same byte take every digest at the same place. -/
theorem PGatesRun.chain_unique {E E' : Env n Ty} {off sep0 : ℕ} {gs : List PGate}
    {rs rs' : List PRead} {e e' : ℕ} (h : PGatesRun E off sep0 gs rs e)
    (h' : PGatesRun E' off sep0 gs rs' e') : chainPlaces sep0 rs = chainPlaces sep0 rs' := by
  induction h generalizing rs' e' with
  | nil =>
    cases h' with
    | nil => rfl
  | @cons off sep0 g gs r rs e hok _ ih =>
    cases h' with
    | @cons _ _ _ _ r' rs'' _ hok' hrun' =>
      obtain ⟨-, hy, -⟩ := hok
      obtain ⟨-, hy', -⟩ := hok'
      have hyy : r.posY = r'.posY := by rw [hy, hy']
      rw [← hyy] at hrun'
      have := ih hrun'
      simp only [chainPlaces, List.map_cons, List.cons.injEq, true_and] at this ⊢
      exact ⟨hyy, this⟩

/-- An entry of the second list of a `Forall₂` has its partner at the same index. -/
theorem forall₂_at {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ (i : ℕ) (b : β), l'[i]? = some b → ∃ a, l[i]? = some a ∧ R a b := by
  induction h with
  | nil =>
    intro i b hb
    simp at hb
  | @cons a b l l' hab _ ih =>
    intro i b' hb
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      exact ⟨a, by simp, hab⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hb ⊢
      exact ih i b' hb

/-- **Case 3 of a chain, in its script codes.** `chainPlaces 0 rs` are the `g + 1` places of the
run and `codes` the script from each of them on. In case 3 of `pool_cases`, `cpool_cases` and
`bpool_cases`, when no gate has a separator in front, gate `i` is in the counted event for the
script codes `i` and `i + 1` of that list: its second code is the first code of the next gate. -/
theorem chain_case3 (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (script : Bytes) {off sepEnd : ℕ}
    {gs : List PGate} {rs : List PRead} (r0 : Bytes → ZMod n) (τ0 : Bytes → Ty)
    (hrun : PGatesRun E off 0 gs rs sepEnd) (hno : ∀ g ∈ gs, g.first = false)
    (hev : List.Forall₂ (fun (g : PGate) (r : PRead) =>
      InEvent E dig g.cap (r0 r.H) (τ0 r.H) (script.drop r.posX) (script.drop r.posY) r.H) gs rs) :
    ∀ (i : ℕ) (r : PRead), rs[i]? = some r → ∃ g cX cY, gs[i]? = some g ∧
      ((chainPlaces 0 rs).map fun p => script.drop p)[i]? = some cX ∧
      ((chainPlaces 0 rs).map fun p => script.drop p)[i + 1]? = some cY ∧
      InEvent E dig g.cap (r0 r.H) (τ0 r.H) cX cY r.H := by
  intro i r hr
  obtain ⟨g, hg, hin⟩ := forall₂_at hev i r hr
  obtain ⟨hx, hy⟩ := hrun.chain_at hno i r hr
  refine ⟨g, script.drop r.posX, script.drop r.posY, hg, ?_, ?_, hin⟩
  · rw [List.getElem?_map, hx]
    rfl
  · rw [List.getElem?_map, hy]
    rfl

/-! ### The chain in the lock with one pool, and in the lock with two banks -/

/-- **The script codes of a chain in the pool lock.** No gate has a separator in front. Then the
`g + 1` places of an accepted run increase strictly from 0 and lie inside the script, and the
`g + 1` script codes are pairwise different. -/
theorem poollock_chain_codes (E : Env n Ty) (L : PoolLock) (hno : ∀ g ∈ L.gates, g.first = false)
    {rs : List PRead} {sepEnd : ℕ} (hrun : PGatesRun E L.gatesOff 0 L.gates rs sepEnd) :
    (chainPlaces 0 rs).Pairwise (· < ·) ∧ (∀ p ∈ chainPlaces 0 rs, p ≤ L.bytes.length) ∧
      ((chainPlaces 0 rs).map fun p => L.bytes.drop p).Pairwise (· ≠ ·) := by
  refine chain_codes_of_run E L.bytes hno ?_ hrun
  have : L.bytes.length = L.gatesOff + ((pgatesProg L.gates).bytes.length +
      (opsProg ((tailOps Pad.none L.fresh).map XOp.base)).bytes.length) := by
    simp [PoolLock.bytes, PoolLock.prog, PoolLock.gatesOff, Prog.bytes_append]
  omega

/-- **The script codes of a chain in the lock with two banks.** -/
theorem bpoollock_chain_codes (E : Env n Ty) (L : BPoolLock)
    (hno : ∀ g ∈ L.gates, g.first = false) {rs : List PRead} {sepEnd : ℕ}
    (hrun : PGatesRun E L.gatesOff 0 L.gates rs sepEnd) :
    (chainPlaces 0 rs).Pairwise (· < ·) ∧ (∀ p ∈ chainPlaces 0 rs, p ≤ L.bytes.length) ∧
      ((chainPlaces 0 rs).map fun p => L.bytes.drop p).Pairwise (· ≠ ·) := by
  refine chain_codes_of_run E L.bytes hno ?_ hrun
  have : L.bytes.length = L.gatesOff + ((pgatesProg L.gates).bytes.length +
      (opsProg ((tailOps Pad.none L.fresh).map XOp.base)).bytes.length) := by
    simp [BPoolLock.bytes, BPoolLock.prog, BPoolLock.gatesOff, Prog.bytes_append]
    omega
  omega

/-- **Both arms of a chain with two banks take their digests over the same script codes.** -/
theorem bpool_chain_codes_same {E E' : Env n Ty} (L : BPoolLock) {rs rs' : List PRead}
    {e e' : ℕ} (h : PGatesRun E L.gatesOff 0 L.gates rs e)
    (h' : PGatesRun E' L.gatesOff 0 L.gates rs' e') :
    (chainPlaces 0 rs).map (fun p => L.bytes.drop p) =
      (chainPlaces 0 rs').map (fun p => L.bytes.drop p) := by
  rw [h.chain_unique h']

/-! ### The lock without banks, with every clamp or with the last only -/

/-- The lock with one pool and no banks: its pool in the order in which the script pushes it,
whether only the last pick has its clamp, its gates and the fresh key. -/
structure CPoolLock where
  pool : List Bytes
  fewClamps : Bool
  gates : List PGate
  fresh : Bytes

/-- The picks: all with a clamp, or only the last. -/
def CPoolLock.picks (L : CPoolLock) : List Op :=
  if L.fewClamps then poolPicksU L.pool.length (L.pool.length + L.gates.length) L.gates.length
  else poolPicks L.pool.length (L.pool.length + L.gates.length) L.gates.length

/-- The pushes, the picks and the drops. -/
def CPoolLock.prefixOps (L : CPoolLock) : List Op :=
  L.pool.map Op.push ++ (L.picks ++ dropOps (L.pool.length - L.gates.length))

/-- The script of the lock. -/
def CPoolLock.prog (L : CPoolLock) : Prog :=
  opsProg (L.prefixOps.map XOp.base) ++
    (pgatesProg L.gates ++ opsProg ((tailOps Pad.none L.fresh).map XOp.base))

def CPoolLock.bytes (L : CPoolLock) : Bytes := L.prog.bytes

/-- The byte at which the first gate starts. -/
def CPoolLock.gatesOff (L : CPoolLock) : ℕ := (opsProg (L.prefixOps.map XOp.base)).bytes.length

/-- There are at most as many gates as commitments, and the numbers of the script are below
2^31. -/
def CPoolLock.Valid (L : CPoolLock) : Prop :=
  L.gates.length ≤ L.pool.length ∧ L.pool.length + 3 * L.gates.length < 2 ^ 31 ∧
    ∀ g ∈ L.gates, g.cap < 2 ^ 31

def CPoolLockAccepts (E : Env n Ty) (L : CPoolLock) (stack : List Bytes) : Prop :=
  ∃ x alt sep, xrun E L.prog 0 ⟨stack, [], 0⟩ = some ⟨[x], alt, sep⟩ ∧ E.truthy x = true

/-- With every clamp, the lock is the lock of `PoolLock.lean`: the same script. -/
theorem CPoolLock.prog_all (pool : List Bytes) (gates : List PGate) (fresh : Bytes) :
    (CPoolLock.mk pool false gates fresh).prog = (PoolLock.mk pool gates fresh).prog := by
  simp [CPoolLock.prog, CPoolLock.prefixOps, CPoolLock.picks, PoolLock.prog, PoolLock.prefixOps]

/-- **The lock without banks, from any witness.** If the lock accepts a witness stack, it is an
index for each gate, the gates' items and one last item. The hashes of the gates' openings with
some rest are a rearrangement of the pool. Every gate's conditions hold and the last item verifies
under the fresh key. `hnum` is needed only where clamps were left out: no commitment reads as a
number. -/
theorem cpoollock_sound (E : Env n Ty) (L : CPoolLock) (hL : L.Valid)
    (hnum : L.fewClamps = true → ∀ c ∈ L.pool, E.numOf c = none)
    (w : List Bytes) (hacc : CPoolLockAccepts E L w) :
    ∃ idx left rs last sepEnd, w = idx ++ (flat rs ++ [last]) ∧ idx.length = L.gates.length ∧
      ((rs.map fun r => E.hash160 r.H) ++ left).Perm L.pool ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh := by
  obtain ⟨hgP, hnumb, hcaps⟩ := hL
  obtain ⟨x, alt, sep, hrun, hx⟩ := hacc
  unfold CPoolLock.prog at hrun
  rw [xrun_append, xrun_opsProg, xrunOps_base] at hrun
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨s1, hs1, rfl⟩ := Option.map_eq_some_iff.mp h1
  -- the pushes, the picks, the drops
  unfold CPoolLock.prefixOps at hs1
  rw [run_append, run_pushes, Option.bind_some, run_append] at hs1
  obtain ⟨s2, hp, hd⟩ := Option.bind_eq_some_iff.mp hs1
  have hpicks : ∃ taken left, taken.length = L.gates.length ∧
      (taken ++ left).Perm L.pool.reverse ∧ L.gates.length ≤ w.length ∧
      (∀ i, i < L.gates.length → ∃ H,
        w[(L.pool.length + L.gates.length - L.pool.length) + 4 * i + 1]? = some H ∧
        taken[i]? = some (E.hash160 H)) ∧
      s2 = ⟨left ++ w.drop L.gates.length, 0⟩ := by
    unfold CPoolLock.picks at hp
    cases hf : L.fewClamps with
    | false =>
      rw [hf] at hp
      exact poolPicks_from_any E L.gates.length L.pool.length (L.pool.length + L.gates.length)
        L.pool.reverse w 0 s2 (by simp) hgP (by omega) (by omega) hp
    | true =>
      rw [hf] at hp
      exact poolPicksU_from_any E L.gates.length L.pool.length (L.pool.length + L.gates.length)
        L.pool.reverse w 0 s2 (fun c hc => hnum hf c (List.mem_reverse.mp hc)) (by simp) hgP
        (by omega) (by omega) hp
  obtain ⟨taken, left, htl, hperm, hwl, hall, rfl⟩ := hpicks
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

/-- **The lock without banks and with the clamp at the last pick only, under contract 4.** Every
commitment of the script has more than four bytes; on chain it has 20. -/
theorem cpoollock_sound_long (E : Env n Ty) (hlong : LongNumberContract E) (L : CPoolLock)
    (hL : L.Valid) (h20 : ∀ c ∈ L.pool, 4 < c.length) (w : List Bytes)
    (hacc : CPoolLockAccepts E L w) :
    ∃ idx left rs last sepEnd, w = idx ++ (flat rs ++ [last]) ∧ idx.length = L.gates.length ∧
      ((rs.map fun r => E.hash160 r.H) ++ left).Perm L.pool ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh :=
  cpoollock_sound E L hL (fun _ c hc => hlong c (h20 c hc)) w hacc

/-- **A party with one spend, at the lock without banks.** The three cases of `pool_cases`. -/
theorem cpool_cases (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (L : CPoolLock) (hL : L.Valid)
    (hnum : L.fewClamps = true → ∀ c ∈ L.pool, E.numOf c = none)
    (hdig : ∀ pos τ, E.digest pos τ = dig (L.bytes.drop pos) τ)
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    (opens shown : List Bytes) (r0 : Bytes → ZMod n) (τ0 : Bytes → Ty)
    (hentries : ∀ c ∈ L.pool, ∃ O ∈ opens, c = E.hash160 O)
    (hparse : ∀ O ∈ opens, ∃ s0, E.parseSig O = some (r0 O, s0, τ0 O))
    (hnodup : L.pool.Nodup) (hshown : shown.length = L.gates.length)
    (w : List Bytes) (hacc : CPoolLockAccepts E L w) :
    ∃ rs sepEnd, PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧
      ((∃ r ∈ rs, ∃ O ∈ opens, HashEvent E O r.H) ∨
       (∃ r ∈ rs, r.H ∈ opens ∧ r.H ∉ shown) ∨
       ((rs.map PRead.H).Perm shown ∧
        List.Forall₂ (fun (g : PGate) (r : PRead) =>
          InEvent E dig g.cap (r0 r.H) (τ0 r.H) (L.bytes.drop r.posX) (L.bytes.drop r.posY) r.H)
          L.gates rs)) := by
  obtain ⟨idx, left, rs, last, sepEnd, -, -, hperm, hgates, -⟩ :=
    cpoollock_sound E L hL hnum w hacc
  exact ⟨rs, sepEnd, hgates, pool_cases_core E dig L.bytes hdig hlen _ opens shown r0 τ0
    hentries hparse hnodup hshown hperm hgates⟩

/-- **The script codes of a chain in the lock without banks.** -/
theorem cpoollock_chain_codes (E : Env n Ty) (L : CPoolLock)
    (hno : ∀ g ∈ L.gates, g.first = false) {rs : List PRead} {sepEnd : ℕ}
    (hrun : PGatesRun E L.gatesOff 0 L.gates rs sepEnd) :
    (chainPlaces 0 rs).Pairwise (· < ·) ∧ (∀ p ∈ chainPlaces 0 rs, p ≤ L.bytes.length) ∧
      ((chainPlaces 0 rs).map fun p => L.bytes.drop p).Pairwise (· ≠ ·) := by
  refine chain_codes_of_run E L.bytes hno ?_ hrun
  have : L.bytes.length = L.gatesOff + ((pgatesProg L.gates).bytes.length +
      (opsProg ((tailOps Pad.none L.fresh).map XOp.base)).bytes.length) := by
    simp [CPoolLock.bytes, CPoolLock.prog, CPoolLock.gatesOff, Prog.bytes_append]
  omega

/-! ### An index below the pool, and a lock given as bytes -/

/-- **An index below the pool at a pick without a clamp ends the run at the next pick.** The pool
has `m` entries, none of which reads as a number, and the index `a` at the pick names a place `ka`
at or below the pool's bottom. Then the pick, if its own hash test passes, takes out an item from
under the pool and leaves all `m` entries of the pool in place (`poolPickU_from_any`). The next
pick fetches its index from depth `m - 1`, which is then an entry of the pool, and the next
instruction that reads it as a number fails (`poolPicksU_none`). So the run ends there, whatever
the rest of the witness is. Under `LongNumberContract` every commitment of more than four bytes
meets `hnum`. -/
theorem outOfPool_next_fails (E : Env n Ty) (m d r : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d)
    (hd : d < 2 ^ 31) (pool rest : List Bytes) (hlen : pool.length = m)
    (hnum : ∀ c ∈ pool, E.numOf c = none) (a : Bytes) (rest' : List Bytes)
    (hrest : rest = a :: rest') (ka : ℕ) (hka : E.numOf a = some ka) (hout : m ≤ ka) (sep : ℕ) :
    run E (poolPickU m d ++ poolPicksU (m - 1) (d + 2) (r + 1)) ⟨pool ++ rest, sep⟩ = none := by
  rw [run_append]
  cases h1 : run E (poolPickU m d) ⟨pool ++ rest, sep⟩ with
  | none => rfl
  | some st1 =>
    simp only [Option.bind_some]
    obtain ⟨a', rest'', ka', ha', hka', hcase⟩ :=
      poolPickU_from_any E m d (by omega) hmd hd pool rest hlen sep st1 h1
    rw [hrest] at ha'
    obtain ⟨rfl, -⟩ := List.cons.inj ha'
    rw [hka] at hka'
    obtain rfl := Option.some.inj hka'
    rcases hcase with ⟨hlt, -⟩ | ⟨-, rest3, rfl⟩
    · omega
    · have hi : m - 1 < pool.length := by omega
      have hc : (pool ++ rest3)[m - 1]? = some pool[m - 1] := by
        rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      exact poolPicksU_none E r (m - 1) (d + 2) (by omega) _ sep _ hc
        (hnum _ (List.getElem_mem hi))

/-- The script read from the bytes `b` by the parser of `XParse.lean` accepts the witness stack
`w`: the run from its first byte leaves exactly one true item. -/
def BytesAccept (E : Env n Ty) (b : Bytes) (w : List Bytes) : Prop :=
  ∃ P, parse b = some P ∧
    ∃ x alt sep, xrun E P 0 ⟨w, [], 0⟩ = some ⟨[x], alt, sep⟩ ∧ E.truthy x = true

/-- **A lock without banks, given as bytes.** The parser reads the bytes `b` as the script of
`L`. Then `b` is that script, and every witness that the script read from `b` accepts is as
`cpoollock_sound` says: an index for each gate, the gates' items and a last item; the openings'
hashes with some rest are a rearrangement of the pool, so no index named an item under the pool;
every gate's conditions hold, and the last item verifies under the fresh key. Under contract 3's
companion `NumberBytes` and contract 4, `LongNumberContract`, and the first three contracts as
every statement about a script. -/
theorem cpool_bytes_sound (E : Env n Ty) (hnumb : NumberBytes E) (hlong : LongNumberContract E)
    (L : CPoolLock) (b : Bytes) (hparse : parse b = some L.prog.norm) (hL : L.Valid)
    (h20 : ∀ c ∈ L.pool, 4 < c.length) (w : List Bytes) (hacc : BytesAccept E b w) :
    L.bytes = b ∧ ∃ idx left rs last sepEnd, w = idx ++ (flat rs ++ [last]) ∧
      idx.length = L.gates.length ∧ ((rs.map fun r => E.hash160 r.H) ++ left).Perm L.pool ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh := by
  obtain ⟨P, hP, x, alt, sep, hrun, hx⟩ := hacc
  rw [hparse] at hP
  obtain rfl := Option.some.inj hP
  refine ⟨parse_eq_norm_bytes hparse, cpoollock_sound_long E hlong L hL h20 w ⟨x, alt, sep, ?_, hx⟩⟩
  rw [← xrun_norm E hnumb L.prog 0]
  exact hrun

/-- **The same for a chain, with its places.** No gate has a separator in front. Then also the
`g + 1` script codes of the run, the bytes `b` from each place on, are pairwise different, and
gate `i` takes the places `i` and `i + 1`. -/
theorem cpool_bytes_chain (E : Env n Ty) (hnumb : NumberBytes E) (hlong : LongNumberContract E)
    (L : CPoolLock) (b : Bytes) (hparse : parse b = some L.prog.norm) (hL : L.Valid)
    (h20 : ∀ c ∈ L.pool, 4 < c.length) (hno : ∀ g ∈ L.gates, g.first = false) (w : List Bytes)
    (hacc : BytesAccept E b w) :
    ∃ idx left rs last sepEnd, w = idx ++ (flat rs ++ [last]) ∧
      idx.length = L.gates.length ∧ ((rs.map fun r => E.hash160 r.H) ++ left).Perm L.pool ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh ∧
      ((chainPlaces 0 rs).map fun p => b.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) := by
  obtain ⟨hb, idx, left, rs, last, sepEnd, hw, hidx, hperm, hgates, hcheck⟩ :=
    cpool_bytes_sound E hnumb hlong L b hparse hL h20 w hacc
  obtain ⟨-, -, hcodes⟩ := cpoollock_chain_codes E L hno hgates
  rw [hb] at hcodes
  exact ⟨idx, left, rs, last, sepEnd, hw, hidx, hperm, hgates, hcheck, hcodes,
    hgates.chain_at hno⟩

end Gate
