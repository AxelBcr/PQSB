import GateProof.Tight

namespace Gate.PayoutReview

open Gate
open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-- Net stack-height change of a successful instruction in the gate VM. -/
def delta : Op → ℤ
  | .push _ | .num _ | .dup | .over | .size => 1
  | .drop | .roll | .min | .lessThanOrEqual | .verify | .checkSig => -1
  | .twoDrop | .equalVerify | .checkSigVerify => -2
  | .pick | .hash160 | .codeSeparator _ => 0

private theorem pickHeight (E : Env n Ty) (a : Bytes) (l : List Bytes) (sep : ℕ) (v : State)
    (h : stepOp E .pick ⟨a :: l, sep⟩ = some v) : v.stack.length = l.length + 1 := by
  cases hk : E.numOf a with
  | none => simp [stepOp, hk] at h
  | some k =>
    cases hj : l[k]? with
    | none => simp [stepOp, hk, hj] at h
    | some x => simp [stepOp, hk, hj] at h; subst v; simp

private theorem rollHeight (E : Env n Ty) (a : Bytes) (l : List Bytes) (sep : ℕ) (v : State)
    (h : stepOp E .roll ⟨a :: l, sep⟩ = some v) : v.stack.length = l.length := by
  cases hk : E.numOf a with
  | none => simp [stepOp, hk] at h
  | some k =>
    cases hj : l[k]? with
    | none => simp [stepOp, hk, hj] at h
    | some x =>
      have hlt : k < l.length := by
        by_contra! hh
        simp [List.getElem?_eq_none hh] at hj
      simp [stepOp, hk, hj] at h
      subst v
      simp [List.length_eraseIdx_of_lt hlt]
      omega

theorem stepHeight (E : Env n Ty) (op : Op) (s v : State) (h : stepOp E op s = some v) :
    (v.stack.length : ℤ) = s.stack.length + delta op := by
  rcases s with ⟨xs, sep⟩
  cases op <;> cases xs with
  | nil => simp_all [stepOp, delta] <;> subst_vars <;> rfl
  | cons a xs =>
    first
    | simpa [delta] using congrArg (fun v : ℕ => (v : ℤ)) (pickHeight E a xs sep v h)
    | have hh := rollHeight E a xs sep v h
      simp [delta, hh]
    | cases xs <;>
        simp_all [stepOp, delta, Option.bind_eq_some_iff, Option.map_eq_some_iff] <;>
        (try split_ifs at *) <;> grind

theorem runHeight (E : Env n Ty) (ops : List Op) (s v : State) (h : run E ops s = some v) :
    (v.stack.length : ℤ) = s.stack.length + (ops.map delta).sum := by
  induction ops generalizing s with
  | nil => simp [run] at h; subst v; simp
  | cons o os ih =>
    obtain ⟨mid, ha, hb⟩ := Option.bind_eq_some_iff.mp h
    have h1 := stepHeight E o s mid ha
    have h2 := ih mid hb
    simp; omega

private theorem dropDelta (m : ℕ) : ((dropOps m).map delta).sum = -(m : ℤ) := by
  unfold dropOps
  split_ifs <;> simp [delta, List.sum_replicate] <;> omega

private theorem gateDelta (g : TightGate) (hh : g.hs ≠ []) :
    (g.ops.map delta).sum = -5 := by
  have hpos := List.length_pos_iff.mpr hh
  simp [TightGate.ops, tightPickOps, pickCoreTight, sizeCheck, checksTightX,
    checksTightY, dropDelta, delta, Function.comp_def, List.map_const', List.sum_replicate]
  omega

/-- Decompose an arbitrary accepting input, including ruling out missing gate items. -/
theorem tightRaw (E : Env n Ty) (g : TightGate) (hh : g.hs ≠ [])
    (xs : List Bytes) (sep : ℕ) (v : State) (acc : run E g.ops ⟨xs, sep⟩ = some v) :
    ∃ w : GateItems, ∃ rest, xs = w.index :: w.B :: w.H :: w.A :: w.T :: rest ∧
      GateOK E g w ∧ v = ⟨rest, g.posMid⟩ := by
  have h := runHeight E g.ops _ _ acc
  rw [gateDelta g hh] at h
  have enough : 5 ≤ xs.length := by dsimp at h; omega
  obtain ⟨i,b,o,a,t,rest,rfl⟩ : ∃ i b o a t rest, xs = i :: b :: o :: a :: t :: rest := by
    cases xs with | nil => simp at enough | cons i xs =>
      cases xs with | nil => simp at enough | cons b xs =>
        cases xs with | nil => simp at enough | cons o xs =>
          cases xs with | nil => simp at enough | cons a xs =>
            cases xs with | nil => simp at enough | cons t rest => exact ⟨_,_,_,_,_,_,rfl⟩
  let w : GateItems := ⟨t, a, o, b, i⟩
  have hr := g.run_ops E hh w rest sep
  change run E g.ops ⟨i :: b :: o :: a :: t :: rest, sep⟩ = _ at hr
  rw [hr] at acc
  split_ifs at acc with ok
  · exact ⟨w, rest, rfl, ok, (Option.some.inj acc).symm⟩

/-- Leaves contain the committed hashes in push order. A fork consumes one selector. -/
inductive Banks where
  | leaf (hashes : List Bytes)
  | fork (yes no : Banks)

/-- Starting after the gate's first separator, execute only the bank-selection fragment. -/
noncomputable def runBanks (E : Env n Ty) : Banks → State → Option State
  | .leaf hs, s => run E (hs.map Op.push) s
  | .fork yes no, ⟨x :: xs, sep⟩ =>
      if E.truthy x then runBanks E yes ⟨xs, sep⟩ else runBanks E no ⟨xs, sep⟩
  | .fork _ _, ⟨[], _⟩ => none

def Banks.leaves : Banks → List (List Bytes)
  | .leaf hs => [hs]
  | .fork yes no => yes.leaves ++ no.leaves

/-- Read the selector bytes from this particular input and return the selected bank and remainder. -/
def Banks.peel (truth : Bytes → Bool) : Banks → List Bytes → Option (List Bytes × List Bytes)
  | .leaf hs, xs => some (hs, xs)
  | .fork yes no, x :: xs => if truth x then yes.peel truth xs else no.peel truth xs
  | .fork _ _, [] => none

private theorem bankLeaf (E : Env n Ty) (b : Banks) (xs : List Bytes) (sep : ℕ) (v : State)
    (hr : runBanks E b ⟨xs, sep⟩ = some v) :
    ∃ hs ∈ b.leaves, ∃ rest, b.peel E.truthy xs = some (hs,rest) ∧
      run E (hs.map Op.push) ⟨rest, sep⟩ = some v := by
  induction b generalizing xs with
  | leaf hs => exact ⟨hs, by simp [Banks.leaves], xs, rfl, hr⟩
  | fork yes no hy hn =>
    cases xs with
    | nil => simp [runBanks] at hr
    | cons x xs =>
      simp only [runBanks] at hr
      split_ifs at hr with ht
      · obtain ⟨hs, hm, tail, hp, h⟩ := hy xs hr
        exact ⟨hs, List.mem_append_left _ hm, tail, by simpa [Banks.peel, ht] using hp, h⟩
      · obtain ⟨hs, hm, tail, hp, h⟩ := hn xs hr
        exact ⟨hs, List.mem_append_right _ hm, tail, by simpa [Banks.peel, ht] using hp, h⟩

structure BankedGate where
  banks : Banks
  cap : ℕ
  posX : ℕ
  posMid : ℕ
  /-- Number of entries per bank as encoded in the shared pick instructions. -/
  width : ℕ

def BankedGate.one (g : BankedGate) (hs : List Bytes) : TightGate :=
  ⟨hs, g.cap, g.posX, g.posMid⟩

def BankedGate.tailOps (g : BankedGate) : List Op :=
  pickCoreTight g.width ++ dropOps (g.width - 1) ++ sizeCheck g.cap ++
    checksTightX ++ [Op.codeSeparator g.posMid] ++ checksTightY

noncomputable def BankedGate.eval (g : BankedGate) (E : Env n Ty) (s : State) : Option State :=
  (stepOp E (.codeSeparator g.posX) s).bind fun start =>
    (runBanks E g.banks start).bind (run E g.tailOps)

def BankedGate.WellFormed (g : BankedGate) : Prop :=
  0 < g.width ∧ ∀ hs ∈ g.banks.leaves, hs.length = g.width

/-- Deterministic trace extraction from raw bytes, independent of cryptographic checks. -/
def BankedGate.inspect (g : BankedGate) (truth : Bytes → Bool) (xs : List Bytes) :
    Option (List Bytes × GateItems × List Bytes) := do
  let (hs, i :: b :: o :: a :: t :: rest) ← g.banks.peel truth xs | none
  return (hs, ⟨t,a,o,b,i⟩, rest)

theorem bankedRaw (E : Env n Ty) (g : BankedGate) (hw : g.WellFormed)
    (s v : State) (ha : g.eval E s = some v) :
    ∃ hs ∈ g.banks.leaves, ∃ w : GateItems, ∃ tail,
      g.inspect E.truthy s.stack = some (hs,w,tail) ∧ GateOK E (g.one hs) w ∧
      v = ⟨tail,g.posMid⟩ := by
  rcases s with ⟨xs, sep⟩
  change (runBanks E g.banks ⟨xs, g.posX⟩).bind (run E g.tailOps) = some v at ha
  obtain ⟨mid, h1, h2⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨hs, hm, rest, hp, hpush⟩ := bankLeaf E g.banks xs g.posX mid h1
  have hwidth := hw.2 hs hm
  have hne : hs ≠ [] := List.length_pos_iff.mp (hwidth ▸ hw.1)
  have eql : (g.one hs).ops = .codeSeparator g.posX :: (hs.map Op.push ++ g.tailOps) := by
    simp [TightGate.ops, BankedGate.one, tightPickOps, BankedGate.tailOps, hwidth, List.append_assoc]
  have hOne : run E (g.one hs).ops ⟨rest, sep⟩ = some v := by
    rw [eql, run, stepOp, Option.bind_some, run_append, hpush, Option.bind_some]
    exact h2
  obtain ⟨w, tail, hshape, ok, rfl⟩ := tightRaw E (g.one hs) hne rest sep v hOne
  refine ⟨hs, hm, w, tail, ?_, ok, rfl⟩
  rw [hshape] at hp
  cases w
  simp [BankedGate.inspect, hp]

/-- Any checked opening which differs from the disclosed one still has to match an entry. -/
theorem openingOrCount [Fintype Ty] (E : Env n Ty) (g : TightGate) (w : GateItems)
    (H : Bytes) (r0 s0 : ZMod n) (h : Ty) (hH : E.parseSig H = some (r0,s0,h))
    (hlen : ∀ b r s τ, E.parseSig b = some (r,s,τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val) (ok : GateOK E g w) :
    (w.H ≠ H ∧ E.hash160 w.H ∈ g.hs) ∨
    (fun τ => (E.digest g.posX τ, E.digest g.posMid τ)) ∈
      txPass E.fn r0 s0 (shortSigs g.cap) h := by
  classical
  by_cases same : w.H = H
  swap
  · obtain ⟨i, _, hm⟩ := ok.1
    exact Or.inl ⟨same, List.mem_reverse.mp (List.mem_of_getElem? hm)⟩
  right
  obtain ⟨_, hcap, ⟨hHA,hTB⟩, hHB,hTA⟩ := ok
  obtain ⟨r1,s1,h1,a,p1,ka,v1⟩ := hHA
  obtain ⟨r,s,τ,b,pT,kb,v2⟩ := hTB
  obtain ⟨r3,s3,h3,b',p3,kb',v3⟩ := hHB
  obtain ⟨r4,s4,h4,a',p4,ka',v4⟩ := hTA
  rw [same,hH] at p1 p3
  rw [pT] at p4
  rw [ka] at ka'
  rw [kb] at kb'
  simp only [Option.some.injEq, Prod.mk.injEq] at p1 p3 p4 ka' kb'
  obtain ⟨rfl,rfl,rfl⟩ := p1
  obtain ⟨rfl,rfl,rfl⟩ := p3
  obtain ⟨rfl,rfl,rfl⟩ := p4
  subst a'; subst b'
  simp only [txPass, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨τ,a,b,r,s,?_,v1,v2,v3,v4⟩
  simp only [shortSigs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨v2.1,v2.2.1,by rw [← hlen w.T r s τ pT v2.1 v2.2.1]; exact hcap⟩

structure Disclosed (n : ℕ) (Ty : Type) where
  H : Bytes
  r0 : ZMod n
  s0 : ZMod n
  ty : Ty

def Counted [Fintype Ty] (E : Env n Ty) (g : BankedGate) (d : Disclosed n Ty) : Prop :=
  (fun τ => (E.digest g.posX τ, E.digest g.posMid τ)) ∈
    txPass E.fn d.r0 d.s0 (shortSigs g.cap) d.ty

/-- Each gate carries the reviewer's chosen disclosed opening as a proof annotation only. -/
noncomputable def lockEval (E : Env n Ty) (fresh : Bytes) :
    List (BankedGate × Disclosed n Ty) → State → Option State
  | [], s => run E [.push fresh, .checkSig] s
  | (g, _) :: gs, s => (g.eval E s).bind (lockEval E fresh gs)

def readLock (truth : Bytes → Bool) :
    List (BankedGate × Disclosed n Ty) → List Bytes → Option (List (List Bytes × GateItems))
  | [], _ => some []
  | (g,_) :: gs, xs => do
    let (hs,w,rest) ← g.inspect truth xs
    let later ← readLock truth gs rest
    return (hs,w) :: later

/-- In each row of the actual witness trace, either the disclosed opening was used and the
digest profile is counted, or the supplied bytes differ and hash to an entry of the chosen bank. -/
def Accounted [Fintype Ty] (E : Env n Ty) (gd : BankedGate × Disclosed n Ty)
    (row : List Bytes × GateItems) : Prop :=
  row.1 ∈ gd.1.banks.leaves ∧ GateOK E (gd.1.one row.1) row.2 ∧
    ((row.2.H = gd.2.H ∧ Counted E gd.1 gd.2) ∨
      (row.2.H ≠ gd.2.H ∧ E.hash160 row.2.H ∈ row.1))

theorem bankedLockSound [Fintype Ty] (E : Env n Ty) (fresh : Bytes)
    (gs : List (BankedGate × Disclosed n Ty)) (s v : State)
    (setup : ∀ gd ∈ gs, gd.1.WellFormed ∧
      E.parseSig gd.2.H = some (gd.2.r0, gd.2.s0, gd.2.ty))
    (hlen : ∀ b r t τ, E.parseSig b = some (r,t,τ) → r ≠ 0 → t ≠ 0 →
      b.length = sigLen r.val t.val)
    (hr : lockEval E fresh gs s = some v) :
    ∃ rows, readLock E.truthy gs s.stack = some rows ∧ List.Forall₂ (Accounted E) gs rows := by
  classical
  induction gs generalizing s with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons gd rest ih =>
    obtain ⟨g,d⟩ := gd
    obtain ⟨mid,hg,hrest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨hw,hH⟩ := setup (g,d) (by simp)
    obtain ⟨hs,hm,w,tail,hread,ok,rfl⟩ := bankedRaw E g hw s mid hg
    obtain ⟨later,hl,rowsOK⟩ := ih _ (fun gd h => setup gd (List.mem_cons_of_mem _ h)) hrest
    refine ⟨(hs,w)::later,?_,.cons ?_ rowsOK⟩
    · change readLock E.truthy rest tail = some later at hl
      simp [readLock,hread,hl]
    · refine ⟨hm,ok,?_⟩
      by_cases same : w.H = d.H
      · left; refine ⟨same,?_⟩
        rcases openingOrCount E (g.one hs) w d.H d.r0 d.s0 d.ty hH hlen ok with other | counted
        · exact (other.1 same).elim
        · exact counted
      · obtain ⟨_, _, hlookup⟩ := ok.1
        exact Or.inr ⟨same,List.mem_reverse.mp (List.mem_of_getElem? hlookup)⟩

/-- P2WSH BIP 143 layout ends in hashOutputs (32 bytes), nLockTime (4) and hash type (4).
The prefix includes the scriptCode and may have any length. -/
def extractOutputs (preimage : Bytes) : Bytes :=
  ((preimage.reverse.drop 8).take 32).reverse

theorem extractOutputs_eq (pre outputs tail : Bytes)
    (hs : outputs.length = 32) (ht : tail.length = 8) :
    extractOutputs (pre ++ outputs ++ tail) = outputs := by
  unfold extractOutputs
  simp [List.reverse_append, ht, hs]

/-- For ALL, distinct serialized output vectors give distinct outer inputs, or an explicit
collision of the inner output hash. Statement permits all other input fields to vary. -/
theorem payoutChange (hashOut : Bytes → Bytes) (hashLen : ∀ b, (hashOut b).length = 32)
    (a b preA preB tailA tailB : Bytes) (htA : tailA.length = 8) (htB : tailB.length = 8)
    (changed : a ≠ b) :
    preA ++ hashOut a ++ tailA ≠ preB ++ hashOut b ++ tailB ∨
      (a ≠ b ∧ hashOut a = hashOut b) := by
  by_cases same : hashOut a = hashOut b
  · exact Or.inr ⟨changed,same⟩
  · left
    intro he
    have hx := congrArg extractOutputs he
    rw [extractOutputs_eq _ _ _ (hashLen a) htA, extractOutputs_eq _ _ _ (hashLen b) htB] at hx
    exact same hx

#print axioms bankedLockSound
#print axioms payoutChange
end Gate.PayoutReview
