/-
The shown opening and the hidden ones.

`Emit.lean` ends with: the opening a gate was shown hashes to an entry of its table. This file
says what follows from that without asking that a hash has one preimage.

* The conditions of a gate are restated with digests of script code as bytes, and the script code
  after each separator is the suffix of the emitted script (`lock_sound_bytes`).
* Soundness is a choice of two (`gate_cases`): the witness is in the counted event for a committed
  opening of the table, or it shows a byte string that differs from that opening and has its
  hash. The same for the earlier script with one opening (`gateScript_sound_or_hash`).
* With one opening of the gate shown before, three cases (`gate_three_cases`): the gate used that
  opening, which the bound for one opening covers; or it used another opening of the table, which
  the spender has to have; or the hash event.
* What a spend leaves hidden, as a count (`card_cellValues`, `chance_hidden_le`).
-/
import GateProof.Emit

namespace Gate

open Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### Digests of script code as bytes -/

/-- A signature check for a script code given as bytes: both items parse, and the signature
verifies under the key for the digest of that script code and of the signature's type. -/
def SigOK (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (code sig key : Bytes) : Prop :=
  ∃ r s τ Q, E.parseSig sig = some (r, s, τ) ∧ E.parseKey key = some Q ∧
    Verify E.fn Q (dig code τ) r s

/-- When the digest for a position is the digest of the script from that byte on, a check at a
position is a check for that suffix of the script. -/
theorem checkSig_code (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (script : Bytes)
    (hdig : ∀ pos τ, E.digest pos τ = dig (script.drop pos) τ) (pos : ℕ) (sig key : Bytes) :
    CheckSig E pos sig key ↔ SigOK E dig (script.drop pos) sig key := by
  unfold CheckSig SigOK
  simp only [hdig]

/-- The conditions of a gate, with the two script codes that its checks sign. -/
def GateHolds (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (g : BGate) (cx cy : Bytes)
    (w : GateItems) : Prop :=
  (∃ h ∈ g.bank.entries, h = E.hash160 w.H) ∧ w.T.length ≤ g.cap ∧
    (SigOK E dig cx w.H w.A ∧ SigOK E dig cx w.T w.B) ∧
    (SigOK E dig cy w.H w.B ∧ SigOK E dig cy w.T w.A)

/-- The gates of a lock went through, in terms of bytes: for each gate, its first two checks sign
the script from after its first separator to the end, and its last two the script from after its
second separator to the end. `tail` is what follows the last gate. -/
inductive GatesHold (E : Env n Ty) (dig : Bytes → Ty → ZMod n) :
    List BGate → Bytes → List Bytes → List GateItems → List Bytes → Prop
  | nil (tail : Bytes) (s : List Bytes) : GatesHold E dig [] tail s [] s
  | cons {g : BGate} {gs : List BGate} {tail : Bytes} {s s1 s2 sels : List Bytes} {w : GateItems}
      {ws : List GateItems} :
      s = sels ++ w.index :: w.B :: w.H :: w.A :: w.T :: s1 →
      GateHolds E dig g (g.codeX ++ lockBytes gs tail) (BGate.codeY ++ lockBytes gs tail) w →
      GatesHold E dig gs tail s1 ws s2 →
      GatesHold E dig (g :: gs) tail s (w :: ws) s2

theorem gatesRun_code (E : Env n Ty) (dig : Bytes → Ty → ZMod n) :
    ∀ (gs : List BGate) (pre tail : Bytes) (s : List Bytes) (ws : List GateItems) (s' : List Bytes),
      (∀ pos τ, E.digest pos τ = dig ((pre ++ lockBytes gs tail).drop pos) τ) →
      GatesRun E pre.length gs s ws s' → GatesHold E dig gs tail s ws s'
  | [], pre, tail, s, ws, s', _, h => by
    cases h
    exact GatesHold.nil tail s
  | g :: gs, pre, tail, s, ws, s', hdig, h => by
    cases h with
    | cons hs hok hrest =>
      have hscript : pre ++ lockBytes (g :: gs) tail = pre ++ (g.bytes ++ lockBytes gs tail) := rfl
      obtain ⟨hentry, hcap, ⟨c1, c2⟩, ⟨c3, c4⟩⟩ := hok
      have cs := checkSig_code E dig _ hdig
      rw [cs, hscript, drop_posX] at c1 c2
      rw [cs, hscript, drop_posMid] at c3 c4
      have hdig' : ∀ pos τ, E.digest pos τ = dig (((pre ++ g.bytes) ++ lockBytes gs tail).drop pos) τ := by
        intro pos τ
        rw [hdig, hscript, List.append_assoc]
      have hrest' := hrest
      rw [← List.length_append] at hrest'
      exact GatesHold.cons hs ⟨hentry, hcap, ⟨c1, c2⟩, ⟨c3, c4⟩⟩
        (gatesRun_code E dig gs (pre ++ g.bytes) tail _ _ s' hdig' hrest')

/-- **The lock as emitted, from any witness, in bytes.** `dig` gives the digest of a script code
and a signature type. If the lock accepts a witness stack, then for every gate the opening shown
hashes to an entry of the gate's table, `T` is within the gate's limit, and the four checks hold:
two for the bytes of the script from after the gate's first separator to its end, two for the
bytes from after its second separator. The last signature verifies under the fresh key for the
bytes after the last separator. -/
theorem lock_sound_bytes (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (gs : List BGate) (pad : Pad)
    (fresh : Bytes) (stack : List Bytes) (hv : ∀ g ∈ gs, g.Valid)
    (hdig : ∀ pos τ, E.digest pos τ = dig ((scriptBytes gs pad fresh).drop pos) τ)
    (hacc : LockAccepts E gs pad fresh stack) :
    ∃ ws last, GatesHold E dig gs (opsBytes (tailOps pad fresh)) stack ws [last] ∧
      SigOK E dig ((scriptBytes gs pad fresh).drop (lastPos 0 gs 0)) last fresh := by
  obtain ⟨ws, last, hrun, hlast⟩ := lock_sound E gs pad fresh stack hv hacc
  refine ⟨ws, last, gatesRun_code E dig gs [] _ stack ws [last] (by simpa [scriptBytes] using hdig)
    (by simpa using hrun), ?_⟩
  exact (checkSig_code E dig _ hdig _ _ _).mp hlast

/-! ### The shown opening: the counted event, or another preimage -/

/-- What the setup commits to for a gate: every hash of the table is the hash of one of the
committed openings, and every committed opening is a signature with the gate's first number `r0`
and the type `τ0`. -/
structure Committed (E : Env n Ty) (g : BGate) (opens : List Bytes) (r0 : ZMod n) (τ0 : Ty) :
    Prop where
  entries : ∀ h ∈ g.bank.entries, ∃ O ∈ opens, h = E.hash160 O
  parse : ∀ O ∈ opens, ∃ s0, E.parseSig O = some (r0, s0, τ0)

/-- The hash event: the witness shows a byte string `H` that is not the committed opening `O` and
has its hash. A second preimage of `HASH160`. -/
def HashEvent (E : Env n Ty) (O H : Bytes) : Prop := H ≠ O ∧ E.hash160 H = E.hash160 O

/-- The counted event for the committed opening `O`: some signature of at most `cap` bytes, of
some type, with some keys, passes the four checks with `O` as the opening, for the digests of the
two script codes. This is the event whose chance `gate_chance` bounds. -/
def InEvent (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (cap : ℕ) (r0 : ZMod n) (τ0 : Ty)
    (cx cy O : Bytes) : Prop :=
  ∃ s0, E.parseSig O = some (r0, s0, τ0) ∧ ∃ τ a b r s, (r, s) ∈ shortSigs (n := n) cap ∧
    Checks E.fn r0 s0 (dig cx τ0) (dig cy τ0) (dig cx τ) (dig cy τ) a b r s

/-- **Soundness of a gate as a choice of two.** If a gate's conditions hold for a witness, then
for one committed opening `O` of its table: the witness shows `O` and is in the counted event for
`O`, or it shows a byte string that differs from `O` and has its hash. No uniqueness of preimages
is assumed. `hlen` is the one line of A3 that the step needs: a signature's bytes are as long as
its strict encoding. -/
theorem gate_cases (E : Env n Ty) (dig : Bytes → Ty → ZMod n) {g : BGate} {opens : List Bytes}
    {r0 : ZMod n} {τ0 : Ty} (hc : Committed E g opens r0 τ0)
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    {cx cy : Bytes} {w : GateItems} (hok : GateHolds E dig g cx cy w) :
    ∃ O ∈ opens, (w.H = O ∧ InEvent E dig g.cap r0 τ0 cx cy O) ∨ HashEvent E O w.H := by
  obtain ⟨⟨h, hmem, hh⟩, hcap, ⟨hHA, hTB⟩, hHB, hTA⟩ := hok
  obtain ⟨O, hO, hhO⟩ := hc.entries h hmem
  refine ⟨O, hO, ?_⟩
  by_cases heq : w.H = O
  swap
  · exact Or.inr ⟨heq, by rw [← hh, hhO]⟩
  left
  refine ⟨heq, ?_⟩
  obtain ⟨s0, hparse⟩ := hc.parse O hO
  obtain ⟨r1, s1, τ1, a, p1, ka, v1⟩ := hHA
  obtain ⟨r, s, τ, b, pT, kb, v2⟩ := hTB
  obtain ⟨r3, s3, τ3, b', p3, kb', v3⟩ := hHB
  obtain ⟨r4, s4, τ4, a', p4, ka', v4⟩ := hTA
  rw [heq, hparse] at p1 p3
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
  exact ⟨v2.1, v2.2.1, by rw [← hlen w.T r s τ pT v2.1 v2.2.1]; exact hcap⟩

/-- **Three cases for a gate, after a spend that showed one of its openings.** The gate used the
opening that was shown before, and is in the counted event for it: the bound for one opening
covers this. Or it used another opening of the table, which the spender has to have. Or the hash
event. -/
theorem gate_three_cases (E : Env n Ty) (dig : Bytes → Ty → ZMod n) {g : BGate}
    {opens : List Bytes} {r0 : ZMod n} {τ0 : Ty} (hc : Committed E g opens r0 τ0)
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    {cx cy : Bytes} {w : GateItems} (hok : GateHolds E dig g cx cy w) (shown : Bytes) :
    (w.H = shown ∧ InEvent E dig g.cap r0 τ0 cx cy shown) ∨
    (∃ O ∈ opens, O ≠ shown ∧ w.H = O ∧ InEvent E dig g.cap r0 τ0 cx cy O) ∨
    (∃ O ∈ opens, HashEvent E O w.H) := by
  obtain ⟨O, hO, hcase | hhash⟩ := gate_cases E dig hc hlen hok
  · by_cases hs : O = shown
    · subst hs; exact Or.inl hcase
    · exact Or.inr (Or.inl ⟨O, hO, hs, hcase⟩)
  · exact Or.inr (Or.inr ⟨O, hO, hhash⟩)

/-- The counted event for an opening is the event `txPass` of `Chance.lean`, for the digests of
the two script codes. So `gate_chance` bounds its chance when those digests are a uniform draw. -/
theorem inEvent_txPass [Fintype Ty] (E : Env n Ty) (dig : Bytes → Ty → ZMod n) {cap : ℕ}
    {r0 s0 : ZMod n} {τ0 : Ty} {cx cy O : Bytes} (hparse : E.parseSig O = some (r0, s0, τ0))
    (h : InEvent E dig cap r0 τ0 cx cy O) :
    (fun τ => (dig cx τ, dig cy τ) : Digests n Ty) ∈ txPass E.fn r0 s0 (shortSigs cap) τ0 := by
  obtain ⟨s0', hparse', τ, a, b, r, s, hmem, hchecks⟩ := h
  rw [hparse] at hparse'
  simp only [Option.some.injEq, Prod.mk.injEq] at hparse'
  obtain ⟨-, rfl, -⟩ := hparse'
  simp only [txPass, mem_filter, mem_univ, true_and]
  exact ⟨τ, a, b, r, s, hmem, hchecks⟩

/-- Every gate of a lock that went through satisfies `P`, when the gate's conditions imply `P`. -/
def GatesAll (P : BGate → Bytes → Bytes → GateItems → Prop) :
    List BGate → Bytes → List GateItems → Prop
  | [], _, [] => True
  | g :: gs, tail, w :: ws =>
    P g (g.codeX ++ lockBytes gs tail) (BGate.codeY ++ lockBytes gs tail) w ∧ GatesAll P gs tail ws
  | _, _, _ => False

theorem gatesHold_all (E : Env n Ty) (dig : Bytes → Ty → ZMod n)
    (P : BGate → Bytes → Bytes → GateItems → Prop)
    (hP : ∀ g cx cy w, GateHolds E dig g cx cy w → P g cx cy w) :
    ∀ {gs : List BGate} {tail : Bytes} {s : List Bytes} {ws : List GateItems} {s' : List Bytes},
      GatesHold E dig gs tail s ws s' → GatesAll P gs tail ws := by
  intro gs tail s ws s' h
  induction h with
  | nil tail s => trivial
  | cons _ hok _ ih => exact ⟨hP _ _ _ _ hok, ih⟩

/-- **The lock, after a spend: three cases for every gate.** `setup` gives for each gate its
committed openings, its first number, the type of its openings, and the opening that the earlier
spend showed. If the lock accepts a witness stack, every gate is in one of the three cases of
`gate_three_cases`, for the bytes of the script that its checks sign. -/
theorem lock_three_cases (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (gs : List BGate) (pad : Pad)
    (fresh : Bytes) (stack : List Bytes) (hv : ∀ g ∈ gs, g.Valid)
    (hdig : ∀ pos τ, E.digest pos τ = dig ((scriptBytes gs pad fresh).drop pos) τ)
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    (opens : BGate → List Bytes) (r0 : BGate → ZMod n) (τ0 : BGate → Ty) (shown : BGate → Bytes)
    (hc : ∀ g, Committed E g (opens g) (r0 g) (τ0 g))
    (hacc : LockAccepts E gs pad fresh stack) :
    ∃ ws, GatesAll (fun g cx cy w =>
        (w.H = shown g ∧ InEvent E dig g.cap (r0 g) (τ0 g) cx cy (shown g)) ∨
        (∃ O ∈ opens g, O ≠ shown g ∧ w.H = O ∧ InEvent E dig g.cap (r0 g) (τ0 g) cx cy O) ∨
        (∃ O ∈ opens g, HashEvent E O w.H)) gs (opsBytes (tailOps pad fresh)) ws := by
  obtain ⟨ws, last, hhold, -⟩ := lock_sound_bytes E dig gs pad fresh stack hv hdig hacc
  exact ⟨ws, gatesHold_all E dig _ (fun g cx cy w hok =>
    gate_three_cases E dig (hc g) hlen hok (shown g)) hhold⟩

/-- **The earlier script with one opening, without a unique preimage.** If it accepts, the witness
is in the counted event for the committed opening `H0`, or it shows another byte string with the
hash of `H0`. `gateScript_sound` is this with the second case assumed away. -/
theorem gateScript_sound_or_hash (E : Env n Ty) {H0 : Bytes} {r0 s0 : ZMod n} {τ0 : Ty}
    (hH0 : E.parseSig H0 = some (r0, s0, τ0))
    (hlen : ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 →
      b.length = sigLen r.val s.val)
    {cap posA posB posMid : ℕ} (hcap31 : cap < 2 ^ 31) {T A B H slot : Bytes}
    (hacc : Accepts E (gateScript (E.hash160 H0) cap posA posB posMid) [slot, H, B, A, T]) :
    (∃ τ a b r s, (r, s) ∈ shortSigs (n := n) cap ∧
      Checks E.fn r0 s0 (E.digest (if E.truthy slot then posA else posB) τ0) (E.digest posMid τ0)
        (E.digest (if E.truthy slot then posA else posB) τ) (E.digest posMid τ) a b r s) ∨
    HashEvent E H0 H := by
  by_cases heq : H = H0
  swap
  · exact Or.inr ⟨heq, ((gateScript_accepts_iff E _ cap posA posB posMid T A B H slot hcap31).mp hacc).1⟩
  subst heq
  left
  obtain ⟨-, hcap, ⟨hHA, hTB⟩, hHB, hTA⟩ := (gateScript_accepts_iff E _ cap posA posB posMid
    T A B H slot hcap31).mp hacc
  obtain ⟨r1, s1, τ1, a, p1, ka, v1⟩ := hHA
  obtain ⟨r, s, τ, b, pT, kb, v2⟩ := hTB
  obtain ⟨r3, s3, τ3, b', p3, kb', v3⟩ := hHB
  obtain ⟨r4, s4, τ4, a', p4, ka', v4⟩ := hTA
  rw [hH0] at p1 p3
  rw [pT] at p4
  rw [kb] at kb'
  rw [ka] at ka'
  simp only [Option.some.injEq, Prod.mk.injEq] at p1 p3 p4 kb' ka'
  obtain ⟨rfl, rfl, rfl⟩ := p1
  obtain ⟨rfl, rfl, rfl⟩ := p3
  obtain ⟨rfl, rfl, rfl⟩ := p4
  subst kb' ka'
  refine ⟨τ, a, b, r, s, ?_, v1, v2, v3, v4⟩
  simp only [shortSigs, mem_filter, mem_univ, true_and]
  exact ⟨v2.1, v2.2.1, by rw [← hlen T r s τ pT v2.1 v2.2.1]; exact hcap⟩

/-! ### What a spend leaves hidden, as a count -/

/-- The second number of an opening as `GateLock` sets it apart: the opening in cell `c` with the
secret offset `v` below `S`. `L` is the gate's bound and `S` the slack, 2^200 in `gate_lock.py`. -/
def cellValue (L S c v : ℕ) : ℕ := 2 * L + 1 + c * (2 * L + 1 + S) + v

/-- Different cells or different offsets give different second numbers. -/
theorem cellValue_inj {L S c c' v v' : ℕ} (hv : v < S) (hv' : v' < S)
    (h : cellValue L S c v = cellValue L S c' v') : c = c' ∧ v = v' := by
  unfold cellValue at h
  have key : ∀ {a b x y : ℕ}, x < S → a < b →
      2 * L + 1 + a * (2 * L + 1 + S) + x ≠ 2 * L + 1 + b * (2 * L + 1 + S) + y := by
    intro a b x y hx hab heq
    have h1 : (a + 1) * (2 * L + 1 + S) ≤ b * (2 * L + 1 + S) := Nat.mul_le_mul_right _ hab
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  rcases Nat.lt_trichotomy c c' with hlt | heq | hgt
  · exact absurd h (key hv hlt)
  · subst heq; exact ⟨rfl, by omega⟩
  · exact absurd h.symm (key hv' hgt)

/-- **The count.** The second numbers that an opening can have in a set of cells: one for each
cell and each offset. After a spend, the hidden openings of the gate are among those of the cells
that the spend did not show. -/
theorem card_cellValues (L S : ℕ) (cells : Finset ℕ) :
    ((cells ×ˢ range S).image (fun p : ℕ × ℕ => cellValue L S p.1 p.2)).card = cells.card * S := by
  rw [card_image_of_injOn, card_product, card_range]
  rintro ⟨c, v⟩ hp ⟨c', v'⟩ hp' h
  simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hp hp'
  obtain ⟨rfl, rfl⟩ := cellValue_inj hp.2 hp'.2 h
  rfl

/-- **A guess at a hidden opening.** When the cell and the offset of a hidden opening are a
uniform draw from the cells left and the `S` offsets, the chance that it is among `q` guesses is at
most `q` over the number of cells left times `S`. -/
theorem chance_hidden_le (S : ℕ) (cells : Finset ℕ) (guesses : Finset (ℕ × ℕ)) :
    chance (univ.filter (fun ω : {p // p ∈ cells ×ˢ range S} => ω.val ∈ guesses)) ≤
      (guesses.card : ℚ) / (cells.card * S : ℕ) := by
  have hcard : Fintype.card {p // p ∈ cells ×ˢ range S} = cells.card * S := by
    rw [Fintype.card_coe, card_product, card_range]
  unfold chance
  rw [hcard]
  gcongr
  have hle : (univ.filter (fun ω : {p // p ∈ cells ×ˢ range S} => ω.val ∈ guesses)).card ≤
      guesses.card :=
    card_le_card_of_injOn (fun ω : {p // p ∈ cells ×ˢ range S} => ω.val)
      (fun ω hω => (mem_filter.mp hω).2) (fun a _ b _ h => Subtype.ext h)
  exact_mod_cast hle

end Gate
