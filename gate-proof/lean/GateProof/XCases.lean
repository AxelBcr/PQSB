/-
The party that has seen one spend, at a lock with secret choices and schedules.

A spend of the lock of `XLock.lean` shows, at each gate, one opening, and one branch secret for
each choice the gate has; and for the lock one schedule secret. This file says what a later
accepted witness can be.

* `xgate_cases`: each gate is in one of three cases. It shows the opening that was shown before
  and runs the branches that were shown before with their secrets, and is then in the counted
  event for the digests of the script code from those branches' places. Or it uses an opening,
  or runs a branch with a secret, that the setup committed to and that was not shown. Or it shows
  a byte string that is no committed value and has the hash of one.
* `xlock_cases`: the same for every gate of an accepted lock, and for the schedule: the schedule
  that was shown, another schedule with its own secret, or another preimage.
* `sched_limits`: with the schedule that ran, the gates that take their limit from the alt stack
  read that schedule's limits in order. `sched_strict`: if every schedule has a limit `c`, an
  accepted witness has a gate whose `T` is at most `c` bytes, whatever schedule ran.

The digests are those of the script's bytes from the place of the branch that ran: a separator in
a branch that did not run sets nothing.
-/
import GateProof.XLock
import GateProof.Shown
import GateProof.Tries

namespace Gate

open Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### What a gate's choices hold -/

/-- The hashes of the branch secrets of a lead. -/
def Lead.hashes : Lead → List Bytes
  | .choice t => t.items.map Prod.snd
  | _ => []

/-- The hashes of the branch secrets of a middle. -/
def Mid.hashes : Mid → List Bytes
  | .choice a b => [a.2, b.2]
  | .three hh hl l => [hh.2, hl.2, l.2]
  | .four hh hl lh ll => [hh.2, hl.2, lh.2, ll.2]
  | .sep => []

omit [Fact n.Prime] in
theorem LeadOK.of_some {E : Env n Ty} {lead : Lead} {off sep0 posX : ℕ} {p : ℕ × Bool × Bytes}
    {u : Bytes} (h : LeadOK E lead off sep0 (some (p, u)) posX) :
    E.hash160 u = p.2.2 ∧ p.2.2 ∈ lead.hashes := by
  cases lead with
  | none => exact absurd h (by simp [LeadOK])
  | sep => exact absurd h (by simp [LeadOK])
  | choice t =>
    obtain ⟨hp, hu, -⟩ := h
    refine ⟨hu, ?_⟩
    have : p.2 ∈ t.items := by
      rw [← Tree.leaves_items choiceCode t off]
      exact List.mem_map_of_mem hp
    exact List.mem_map_of_mem this

omit [Fact n.Prime] in
theorem MidOK.of_some {E : Env n Ty} {mid : Mid} {off posX posY : ℕ} {p : ℕ × Bool × Bytes}
    {u : Bytes} (h : MidOK E mid off posX (some (p, u)) posY) :
    E.hash160 u = p.2.2 ∧ p.2.2 ∈ mid.hashes := by
  cases mid with
  | sep => exact absurd h (by simp [MidOK])
  | choice a b =>
    obtain ⟨hp, hu, -⟩ := h
    refine ⟨hu, ?_⟩
    simp only [Tree.leaves, List.mem_append, List.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [Mid.hashes]
  | three hh hl l =>
    obtain ⟨hp, hu, -⟩ := h
    refine ⟨hu, ?_⟩
    simp only [threeLeaves, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [Mid.hashes]
  | four hh hl lh ll =>
    obtain ⟨hp, hu, -⟩ := h
    refine ⟨hu, ?_⟩
    simp only [fourTree, Tree.leaves, List.mem_append, List.mem_singleton] at hp
    rcases hp with (rfl | rfl) | (rfl | rfl) <;> simp [Mid.hashes]

/-- What the setup commits to at a gate, and what a spend showed there. Every hash of the table
is the hash of a committed opening, and every committed opening is a signature with the gate's
first number and type. `sec` names, for the hash of each branch, the secret that the setup made
it from. `shownO`, `shownLead` and `shownMid` are the opening and the branches of the spend that
was seen. -/
structure XSetup (E : Env n Ty) (g : XGate) where
  opens : List Bytes
  r0 : ZMod n
  τ0 : Ty
  entries : ∀ hs ∈ g.bank.items, ∀ h ∈ hs, ∃ O ∈ opens, h = E.hash160 O
  parse : ∀ O ∈ opens, ∃ s0, E.parseSig O = some (r0, s0, τ0)
  sec : Bytes → Bytes
  sec_hash : ∀ h, h ∈ g.lead.hashes ∨ h ∈ g.mid.hashes → E.hash160 (sec h) = h
  shownO : Bytes
  shownLead : Option (ℕ × Bool × Bytes)
  shownMid : Option (ℕ × Bool × Bytes)

/-- **Case 1.** The gate shows the opening that was shown before. Every branch that ran is the
one that was shown before, with its committed secret. And some signature within the limit that
the gate read, of some type, with some keys, passes the four checks for the digests of the
script's bytes from the two places where the script code started. -/
def XCase1 (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (script : Bytes) {g : XGate}
    (S : XSetup E g) (r : XRead) : Prop :=
  r.w.H = S.shownO ∧
  (∀ p u, r.lead = some (p, u) → S.shownLead = some p ∧ u = S.sec p.2.2) ∧
  (∀ p u, r.mid = some (p, u) → S.shownMid = some p ∧ u = S.sec p.2.2) ∧
  InEvent E dig r.cap S.r0 S.τ0 (script.drop r.posX) (script.drop r.posY) S.shownO

/-- **Case 2.** The gate uses something that the setup committed to and that the spend did not
show: another opening of the table, or a branch other than the one shown, with that branch's
secret. -/
def XCase2 (E : Env n Ty) {g : XGate} (S : XSetup E g) (r : XRead) : Prop :=
  (∃ O ∈ S.opens, O ≠ S.shownO ∧ r.w.H = O) ∨
  (∃ p, r.lead = some (p, S.sec p.2.2) ∧ S.shownLead ≠ some p) ∨
  (∃ p, r.mid = some (p, S.sec p.2.2) ∧ S.shownMid ≠ some p)

/-- **Case 3.** The gate shows a byte string that is not the committed value and has its hash:
for an opening or for a branch secret. -/
def XCase3 (E : Env n Ty) {g : XGate} (S : XSetup E g) (r : XRead) : Prop :=
  (∃ O ∈ S.opens, HashEvent E O r.w.H) ∨
  (∃ p u, r.lead = some (p, u) ∧ HashEvent E (S.sec p.2.2) u) ∨
  (∃ p u, r.mid = some (p, u) ∧ HashEvent E (S.sec p.2.2) u)

/-- Four checks that hold for an opening that parses give the counted event. -/
theorem inEvent_of_checks (E : Env n Ty) (dig : Bytes → Ty → ZMod n) {cap : ℕ} {r0 s0 : ZMod n}
    {τ0 : Ty} {cx cy H A B T : Bytes} (hparse : E.parseSig H = some (r0, s0, τ0))
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    (hcap : T.length ≤ cap) (hHA : SigOK E dig cx H A) (hTB : SigOK E dig cx T B)
    (hHB : SigOK E dig cy H B) (hTA : SigOK E dig cy T A) :
    InEvent E dig cap r0 τ0 cx cy H := by
  obtain ⟨r1, s1, τ1, a, p1, ka, v1⟩ := hHA
  obtain ⟨r, s, τ, b, pT, kb, v2⟩ := hTB
  obtain ⟨r3, s3, τ3, b', p3, kb', v3⟩ := hHB
  obtain ⟨r4, s4, τ4, a', p4, ka', v4⟩ := hTA
  rw [hparse] at p1 p3
  rw [pT] at p4
  rw [kb] at kb'
  rw [ka] at ka'
  simp only [Option.some.injEq, Prod.mk.injEq] at p1 p3 p4 kb' ka'
  obtain ⟨rfl, rfl, rfl⟩ := p1
  obtain ⟨rfl, rfl, rfl⟩ := p3
  obtain ⟨rfl, rfl, rfl⟩ := p4
  subst kb' ka'
  refine ⟨s0, hparse, τ, a, b, r, s, ?_, v1, v2, v3, v4⟩
  simp only [shortSigs, mem_filter, mem_univ, true_and]
  exact ⟨v2.1, v2.2.1, by rw [← hlen T r s τ pT v2.1 v2.2.1]; exact hcap⟩

/-- **Three cases for a gate.** `hdig` says that the digest for a place is the digest of the
script's bytes from that place. `hlen` is the one line of A3: a signature's bytes are as long as
its strict encoding. -/
theorem xgate_cases (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (script : Bytes)
    (hdig : ∀ pos τ, E.digest pos τ = dig (script.drop pos) τ)
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    {g : XGate} (S : XSetup E g) {off sep0 : ℕ} {alt alt' : List Bytes} {r : XRead}
    (hok : XGateOK E g off sep0 alt alt' r) :
    XCase1 E dig script S r ∨ XCase2 E S r ∨ XCase3 E S r := by
  obtain ⟨hlead, ⟨hs, hhs, hH⟩, -, hcap, ⟨c1, c2⟩, hmid, ⟨c3, c4⟩, -⟩ := hok
  obtain ⟨O, hO, hhO⟩ := S.entries hs hhs _ hH
  -- the opening
  by_cases hHO : r.w.H = O
  swap
  · exact Or.inr (Or.inr (Or.inl ⟨O, hO, hHO, hhO⟩))
  by_cases hOs : O = S.shownO
  swap
  · exact Or.inr (Or.inl (Or.inl ⟨O, hO, hOs, hHO⟩))
  -- the branch of the lead
  by_cases hl3 : ∃ p u, r.lead = some (p, u) ∧ u ≠ S.sec p.2.2
  · obtain ⟨p, u, hr, hne⟩ := hl3
    rw [hr] at hlead
    obtain ⟨hu, hmem⟩ := hlead.of_some
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, u, hr, hne, by rw [hu, S.sec_hash _ (Or.inl hmem)]⟩)))
  by_cases hl2 : ∃ p u, r.lead = some (p, u) ∧ S.shownLead ≠ some p
  · obtain ⟨p, u, hr, hne⟩ := hl2
    have hu : u = S.sec p.2.2 := by
      by_contra hc
      exact hl3 ⟨p, u, hr, hc⟩
    exact Or.inr (Or.inl (Or.inr (Or.inl ⟨p, by rw [hr, hu], hne⟩)))
  -- the branch of the middle
  by_cases hm3 : ∃ p u, r.mid = some (p, u) ∧ u ≠ S.sec p.2.2
  · obtain ⟨p, u, hr, hne⟩ := hm3
    rw [hr] at hmid
    obtain ⟨hu, hmem⟩ := hmid.of_some
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, u, hr, hne, by rw [hu, S.sec_hash _ (Or.inr hmem)]⟩)))
  by_cases hm2 : ∃ p u, r.mid = some (p, u) ∧ S.shownMid ≠ some p
  · obtain ⟨p, u, hr, hne⟩ := hm2
    have hu : u = S.sec p.2.2 := by
      by_contra hc
      exact hm3 ⟨p, u, hr, hc⟩
    exact Or.inr (Or.inl (Or.inr (Or.inr ⟨p, by rw [hr, hu], hne⟩)))
  -- everything is what was shown
  left
  push_neg at hl3 hl2 hm3 hm2
  obtain ⟨s0, hparse⟩ := S.parse O hO
  have cs := checkSig_code E dig script hdig
  rw [cs] at c1 c2 c3 c4
  refine ⟨hHO.trans hOs, fun p u hr => ⟨hl2 p u hr, hl3 p u hr⟩,
    fun p u hr => ⟨hm2 p u hr, hm3 p u hr⟩, ?_⟩
  rw [← hOs, ← hHO]
  exact inEvent_of_checks E dig (hHO ▸ hparse) hlen hcap c1 c2 c3 c4

omit [Fact n.Prime] in
/-- When the branch that ran is the one that was shown, the script code starts at that branch's
place. So in case 1 the two digests are those of the places of the branches that were shown. -/
theorem LeadOK.place_eq {E : Env n Ty} {lead : Lead} {off sep0 posX : ℕ}
    {p : ℕ × Bool × Bytes} {u : Bytes} (h : LeadOK E lead off sep0 (some (p, u)) posX) :
    posX = place p sep0 := by
  cases lead with
  | none => exact absurd h (by simp [LeadOK])
  | sep => exact absurd h (by simp [LeadOK])
  | choice t => exact h.2.2

omit [Fact n.Prime] in
theorem MidOK.place_eq {E : Env n Ty} {mid : Mid} {off posX posY : ℕ}
    {p : ℕ × Bool × Bytes} {u : Bytes} (h : MidOK E mid off posX (some (p, u)) posY) :
    posY = place p posX := by
  cases mid with
  | sep => exact absurd h (by simp [MidOK])
  | choice a b => exact h.2.2
  | three hh hl l => exact h.2.2
  | four hh hl lh ll => exact h.2.2

/-! ### The lock -/

theorem XGatesRun.forall₂ {E : Env n Ty} {P : XGate → XRead → Prop}
    (hP : ∀ g off sep0 alt alt' r, XGateOK E g off sep0 alt alt' r → P g r)
    {off : ℕ} {gs : List XGate} {st st' : XState} {rs : List XRead}
    (h : XGatesRun E off gs st rs st') : List.Forall₂ P gs rs := by
  induction h with
  | nil off st => exact List.Forall₂.nil
  | cons _ hok _ ih => exact List.Forall₂.cons (hP _ _ _ _ _ _ hok) ih

/-- The schedule: none, or the one that ran with the item shown for it. `secS` names the secret
that the setup made a schedule's hash from, and `shown` is the schedule of the spend that was
seen. The three cases: that schedule with its secret, another schedule with its own secret, or
a byte string that is no committed secret and has the hash of one. -/
def SchedCases (E : Env n Ty) (secS : Bytes → Bytes) (shown : Option (Bytes × List ℕ)) :
    Option ((Bytes × List ℕ) × Bytes) → Prop
  | none => True
  | some (a, u) =>
    (shown = some a ∧ u = secS a.1) ∨ (shown ≠ some a ∧ u = secS a.1) ∨ HashEvent E (secS a.1) u

/-- **The lock, after a spend.** If the lock accepts a witness stack, whatever it holds, then the
schedule is in one of its three cases, and every gate is in one of the three cases of
`xgate_cases`, for the bytes of the lock's own script. The limits that gates read from the alt
stack are the first limits of the schedule that ran, in order. -/
theorem xlock_cases (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (L : XLock) (hL : L.Valid)
    (hdig : ∀ pos τ, E.digest pos τ = dig (L.bytes.drop pos) τ)
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    (S : ∀ g, XSetup E g) (secS : Bytes → Bytes)
    (hsecS : ∀ t k, L.sched = some (t, k) → ∀ a ∈ t.items, E.hash160 (secS a.1) = a.1)
    (hcaps : ∀ t k, L.sched = some (t, k) → ∀ a ∈ t.items, ∀ c ∈ a.2, c < 2 ^ 31)
    (shown : Option (Bytes × List ℕ)) (stack : List Bytes) (hacc : XLockAccepts E L stack) :
    ∃ sc rs, SchedCases E secS shown sc ∧
      List.Forall₂ (fun g r => XCase1 E dig L.bytes (S g) r ∨ XCase2 E (S g) r ∨ XCase3 E (S g) r)
        L.gates rs ∧
      (∀ a u, sc = some (a, u) → altCaps L.gates rs <+: a.2) ∧
      (sc = none → altCaps L.gates rs = []) := by
  obtain ⟨sc, pre, s0, alt0, rs, last, alt', sep', -, hsc, hgates, -⟩ :=
    xlock_sound E L hL stack hacc
  refine ⟨sc, rs, ?_, hgates.forall₂ (fun g off sep0 alt alt'' r hok =>
    xgate_cases E dig L.bytes hdig hlen (S g) hok), ?_, ?_⟩
  · cases hs : L.sched with
    | none =>
      rw [hs] at hsc
      cases sc with
      | none => trivial
      | some au => exact absurd hsc (by simp [SchedOK])
    | some tk =>
      obtain ⟨t, k⟩ := tk
      rw [hs] at hsc
      cases sc with
      | none => exact absurd hsc (by simp [SchedOK])
      | some au =>
        obtain ⟨a, u⟩ := au
        obtain ⟨ha, hu, -⟩ := hsc
        by_cases h3 : u = secS a.1
        · by_cases h1 : shown = some a
          · exact Or.inl ⟨h1, h3⟩
          · exact Or.inr (Or.inl ⟨h1, h3⟩)
        · exact Or.inr (Or.inr ⟨h3, by rw [hu, hsecS t k hs a ha]⟩)
  · intro a u hsome
    subst hsome
    cases hs : L.sched with
    | none => rw [hs] at hsc; exact absurd hsc (by simp [SchedOK])
    | some tk =>
      obtain ⟨t, k⟩ := tk
      rw [hs] at hsc
      obtain ⟨ha, -, halt⟩ := hsc
      exact hgates.altRead a.2 halt (hcaps t k hs a ha)
  · intro hnone
    subst hnone
    cases hs : L.sched with
    | none =>
      rw [hs] at hsc
      have halt : alt0 = ([] : List ℕ).map E.ofNum := by simpa [SchedOK] using hsc
      have := hgates.altRead [] halt (by simp)
      simpa using this
    | some tk => rw [hs] at hsc; exact absurd hsc (by simp [SchedOK])

/-- **Every schedule has a strict gate.** If every schedule of the lock has the limit `c` among
its limits, and the lock has as many gates that take their limit from the alt stack as a
schedule has limits, then an accepted witness has a gate whose `T` is at most `c` bytes long,
whichever schedule ran. -/
theorem sched_strict (E : Env n Ty) (L : XLock) (hL : L.Valid) (t : Tree (Bytes × List ℕ))
    (k c : ℕ) (hs : L.sched = some (t, k)) (hk : altGates L.gates = k)
    (hstrict : ∀ a ∈ t.items, c ∈ a.2) (hcaps : ∀ a ∈ t.items, ∀ c' ∈ a.2, c' < 2 ^ 31)
    (stack : List Bytes) (hacc : XLockAccepts E L stack) :
    ∃ sc pre s0 alt0 rs last alt' sep',
      XGatesRun E L.head.bytes.length L.gates ⟨s0, alt0, 0⟩ rs ⟨[last], alt', sep'⟩ ∧
      stack = pre ++ s0 ∧ SchedOK E L.sched sc alt0 ∧ ∃ r ∈ rs, r.w.T.length ≤ c := by
  obtain ⟨sc, pre, s0, alt0, rs, last, alt', sep', hstack, hsc, hgates, -⟩ :=
    xlock_sound E L hL stack hacc
  refine ⟨sc, pre, s0, alt0, rs, last, alt', sep', hgates, hstack, hsc, ?_⟩
  rw [hs] at hsc
  cases sc with
  | none => exact absurd hsc (by simp [SchedOK])
  | some au =>
    obtain ⟨a, u⟩ := au
    obtain ⟨ha, -, halt⟩ := hsc
    have hpre := hgates.altRead a.2 halt (hcaps a ha)
    have hlen : (altCaps L.gates rs).length = a.2.length := by
      rw [hgates.altCaps_length, hk]
      exact (hL.2.1 |> fun h => by rw [hs] at h; exact (h a ha).symm)
    have heq : altCaps L.gates rs = a.2 := hpre.eq_of_length hlen
    exact hgates.altCaps_met c (by rw [heq]; exact hstrict a ha)

/-- **Case 1 is the event that the bounds are about.** The counted event of a gate, for an
opening that parses, says that the two digests of the opening's type, at the two places where the
script code started, lie in `passGiven`: the set whose chance `gate_chance_given` bounds, whatever
the digests of the other types are. So the bound of a gate, of a lock (`lock_chance_given`) and of
repeated tries (`lock_chance_tries`) apply to case 1 as they stand, with the limit that the gate
read. -/
theorem inEvent_passGiven [Fintype Ty] (E : Env n Ty) (dig : Bytes → Ty → ZMod n) {cap : ℕ}
    {r0 s0 : ZMod n} {τ0 : Ty} {cx cy O : Bytes} (hparse : E.parseSig O = some (r0, s0, τ0))
    (h : InEvent E dig cap r0 τ0 cx cy O) :
    (dig cx τ0, dig cy τ0) ∈
      passGiven E.fn r0 s0 (shortSigs cap) τ0 (fun τ => (dig cx τ, dig cy τ)) := by
  have := inEvent_txPass E dig hparse h
  exact (mem_txPass_iff (fun τ => (dig cx τ, dig cy τ))).mp this

end Gate
