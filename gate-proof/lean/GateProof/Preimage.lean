/-
The signing preimage of BIP 143, and what it covers.

A signature check in a SegWit version 0 script signs the double SHA-256 of a byte string, the
preimage, that BIP 143 builds from the transaction, the input, the script code and the signature
type. The rest of the project takes the digest as a uniform draw. This file is about the step in
front of that: which transactions give the same preimage, and so the same digest whatever the
hash is.

* `preimage`: the preimage as bytes, from a transaction, an input index, a type byte, the script
  code and the amount. `H` is the double SHA-256 that BIP 143 uses for its three inner hashes. It
  is a parameter with outputs of 32 bytes.
* `preimage_eq_iff`: two preimages are equal exactly when their ten fields are.
* `preimage_all_outputs`: for a type whose base is ALL, equal preimages have equal outputs, or
  `H` has a collision. `preimage_all_tx`: for ALL without ANYONECANPAY, they are preimages of
  the same transaction, or `H` has a collision.
* `preimage_code`: equal preimages have equal script code. So the two digests of a gate, and the
  digests of two gates, never share a preimage.
* `preimage_single`, `preimage_single_no_output`, `preimage_none`: what a type whose base is
  SINGLE or NONE does not cover.

The transaction is the part that a signature can cover: version, the outpoint and the sequence of
every input, the outputs, the locktime. Witnesses are not covered by any type.
-/
import GateProof.Script

namespace Gate

/-! ### Lengths in front of data -/

/-- Bitcoin's compact size for a number below 2^32: one byte below 253, `0xfd` and two bytes below
2^16, `0xfe` and four bytes above. -/
def varint (k : ℕ) : Bytes :=
  if k < 253 then [UInt8.ofNat k]
  else if k < 65536 then [0xfd, UInt8.ofNat (k % 256), UInt8.ofNat (k / 256)]
  else [0xfe, UInt8.ofNat (k % 256), UInt8.ofNat (k / 256 % 256), UInt8.ofNat (k / 65536 % 256),
    UInt8.ofNat (k / 16777216)]

theorem u8_mod {a : ℕ} {c : UInt8} (h : UInt8.ofNat a = c) : a % 256 = c.toNat := by
  rw [← h]; simp

theorem u8_eq_mod {a b : ℕ} (h : UInt8.ofNat a = UInt8.ofNat b) : a % 256 = b % 256 := by
  have := congrArg UInt8.toNat h
  simpa using this

/-- A compact size tells where it ends: no data after two different lengths makes the same
bytes. -/
theorem varint_inj {a b : ℕ} {x y : Bytes} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : varint a ++ x = varint b ++ y) : a = b ∧ x = y := by
  have e253 : (253 : UInt8).toNat = 253 := rfl
  have e254 : (254 : UInt8).toNat = 254 := rfl
  unfold varint at h
  split_ifs at h <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  all_goals first
    | (obtain ⟨h1, rfl⟩ := h
       have := u8_eq_mod h1; exact ⟨by omega, rfl⟩)
    | (exfalso; obtain ⟨h1, -⟩ := h; have := u8_mod h1; omega)
    | (exfalso; obtain ⟨h1, -⟩ := h; have := u8_mod h1.symm; omega)
    | (exfalso; exact absurd h.1 (by decide))
    | skip
  · obtain ⟨-, h1, h2, rfl⟩ := h
    have e1 := u8_eq_mod h1
    have e2 := u8_eq_mod h2
    exact ⟨by omega, rfl⟩
  · obtain ⟨-, h1, h2, h3, h4, rfl⟩ := h
    have e1 := u8_eq_mod h1
    have e2 := u8_eq_mod h2
    have e3 := u8_eq_mod h3
    have e4 := u8_eq_mod h4
    exact ⟨by omega, rfl⟩

/-- Lists of byte strings of one length, laid end to end, can be told apart. -/
theorem flatten_inj {k : ℕ} (hk : 0 < k) : ∀ {l l' : List Bytes}, (∀ p ∈ l, p.length = k) →
    (∀ p ∈ l', p.length = k) → l.flatten = l'.flatten → l = l'
  | [], [], _, _, _ => rfl
  | [], p :: l', _, h', h => by
    have := congrArg List.length h
    simp [h' p (by simp)] at this
    omega
  | p :: l, [], h, _, h'' => by
    have := congrArg List.length h''
    simp [h p (by simp)] at this
    omega
  | p :: l, p' :: l', h, h', h'' => by
    simp only [List.flatten_cons] at h''
    obtain ⟨rfl, hrest⟩ := List.append_inj h'' (by rw [h p (by simp), h' p' (by simp)])
    rw [flatten_inj hk (fun q hq => h q (by simp [hq])) (fun q hq => h' q (by simp [hq])) hrest]

/-! ### Outputs -/

/-- An output: its value, 8 bytes, and its script. -/
structure Out where
  value : Bytes
  script : Bytes

/-- An output as BIP 143 hashes it: the value, the length of the script, the script. -/
def serOut (o : Out) : Bytes := o.value ++ (varint o.script.length ++ o.script)

/-- All outputs, one after the other. -/
def serOuts (l : List Out) : Bytes := l.flatMap serOut

/-- A value of 8 bytes and a script of fewer than 2^32. -/
def Out.WF (o : Out) : Prop := o.value.length = 8 ∧ o.script.length < 2 ^ 32

theorem serOut_inj {o o' : Out} {x y : Bytes} (ho : o.WF) (ho' : o'.WF)
    (h : serOut o ++ x = serOut o' ++ y) : o = o' ∧ x = y := by
  unfold serOut at h
  simp only [List.append_assoc] at h
  obtain ⟨hv, hrest⟩ := List.append_inj h (by rw [ho.1, ho'.1])
  obtain ⟨hl, hrest'⟩ := varint_inj ho.2 ho'.2 hrest
  obtain ⟨hs, hxy⟩ := List.append_inj hrest' hl
  refine ⟨?_, hxy⟩
  cases o; cases o'; simp_all

/-- Different lists of outputs are hashed as different bytes. -/
theorem serOuts_inj : ∀ {l l' : List Out}, (∀ o ∈ l, o.WF) → (∀ o ∈ l', o.WF) →
    serOuts l = serOuts l' → l = l'
  | [], [], _, _, _ => rfl
  | [], o :: l', _, h', h => by
    have := congrArg List.length h
    simp [serOuts, serOut, (h' o (by simp)).1] at this
    all_goals omega
  | o :: l, [], h, _, h'' => by
    have := congrArg List.length h''
    simp [serOuts, serOut, (h o (by simp)).1] at this
  | o :: l, o' :: l', h, h', h'' => by
    simp only [serOuts, List.flatMap_cons] at h''
    obtain ⟨rfl, hrest⟩ := serOut_inj (h o (by simp)) (h' o' (by simp)) h''
    rw [serOuts_inj (fun q hq => h q (by simp [hq])) (fun q hq => h' q (by simp [hq])) hrest]

/-! ### The transaction and the type -/

/-- The part of a transaction that a signature can cover. -/
structure Tx where
  /-- 4 bytes -/
  version : Bytes
  /-- for every input the outpoint it spends, 36 bytes -/
  prevouts : List Bytes
  /-- for every input its sequence, 4 bytes -/
  sequences : List Bytes
  outs : List Out
  /-- 4 bytes -/
  locktime : Bytes

structure Tx.WF (tx : Tx) : Prop where
  version : tx.version.length = 4
  locktime : tx.locktime.length = 4
  prevouts : ∀ p ∈ tx.prevouts, p.length = 36
  sequences : ∀ s ∈ tx.sequences, s.length = 4
  outs : ∀ o ∈ tx.outs, o.WF

/-- The base of a signature type: what it covers of the outputs. -/
inductive Base
  | all
  | none
  | single
  deriving DecidableEq

/-- The base of a type byte, as BIP 143 reads it: the low five bits, 2 for NONE, 3 for SINGLE,
anything else ALL. -/
def baseOf (t : UInt8) : Base :=
  if t &&& 0x1f = 2 then .none else if t &&& 0x1f = 3 then .single else .all

/-- The bit ANYONECANPAY of a type byte. -/
def acp (t : UInt8) : Bool := t &&& 0x80 != 0

/-- 32 zero bytes. -/
def zero32 : Bytes := List.replicate 32 0

variable (H : Bytes → Bytes)

def hashPrevouts (tx : Tx) (t : UInt8) : Bytes :=
  if acp t then zero32 else H tx.prevouts.flatten

def hashSequence (tx : Tx) (t : UInt8) : Bytes :=
  if acp t = true ∨ baseOf t ≠ .all then zero32 else H tx.sequences.flatten

/-- The hash of the outputs for input `i`: all of them for ALL, the one at the input's index for
SINGLE when there is one, and zero bytes otherwise. -/
def hashOutputs (tx : Tx) (i : ℕ) (t : UInt8) : Bytes :=
  match baseOf t with
  | .all => H (serOuts tx.outs)
  | .single => match tx.outs[i]? with
    | some o => H (serOut o)
    | .none => zero32
  | .none => zero32

/-- The ten fields of a preimage. -/
@[ext] structure Fields where
  version : Bytes
  hashPrevouts : Bytes
  hashSequence : Bytes
  outpoint : Bytes
  code : Bytes
  amount : Bytes
  sequence : Bytes
  hashOutputs : Bytes
  locktime : Bytes
  type : UInt8

/-- The fields as bytes, in the order of BIP 143. The script code has its length in front, and
the type byte is written as four bytes. -/
def Fields.bytes (f : Fields) : Bytes :=
  (f.version ++ (f.hashPrevouts ++ (f.hashSequence ++ f.outpoint))) ++
    ((varint f.code.length ++ f.code) ++
      (f.amount ++ (f.sequence ++ (f.hashOutputs ++ (f.locktime ++ [f.type, 0, 0, 0])))))

structure Fields.WF (f : Fields) : Prop where
  version : f.version.length = 4
  hashPrevouts : f.hashPrevouts.length = 32
  hashSequence : f.hashSequence.length = 32
  outpoint : f.outpoint.length = 36
  code : f.code.length < 2 ^ 32
  amount : f.amount.length = 8
  sequence : f.sequence.length = 4
  hashOutputs : f.hashOutputs.length = 32
  locktime : f.locktime.length = 4

/-- The bytes give the fields back. -/
theorem Fields.bytes_inj {f g : Fields} (hf : f.WF) (hg : g.WF) (h : f.bytes = g.bytes) : f = g := by
  unfold Fields.bytes at h
  obtain ⟨hhead, hrest⟩ := List.append_inj h (by
    simp [hf.version, hf.hashPrevouts, hf.hashSequence, hf.outpoint,
      hg.version, hg.hashPrevouts, hg.hashSequence, hg.outpoint])
  obtain ⟨hcode, htail⟩ := List.append_inj' hrest (by
    simp [hf.amount, hf.sequence, hf.hashOutputs, hf.locktime,
      hg.amount, hg.sequence, hg.hashOutputs, hg.locktime])
  obtain ⟨h1, hhead⟩ := List.append_inj hhead (by rw [hf.version, hg.version])
  obtain ⟨h2, hhead⟩ := List.append_inj hhead (by rw [hf.hashPrevouts, hg.hashPrevouts])
  obtain ⟨h3, h4⟩ := List.append_inj hhead (by rw [hf.hashSequence, hg.hashSequence])
  obtain ⟨h6, htail⟩ := List.append_inj htail (by rw [hf.amount, hg.amount])
  obtain ⟨h7, htail⟩ := List.append_inj htail (by rw [hf.sequence, hg.sequence])
  obtain ⟨h8, htail⟩ := List.append_inj htail (by rw [hf.hashOutputs, hg.hashOutputs])
  obtain ⟨h9, h10⟩ := List.append_inj htail (by rw [hf.locktime, hg.locktime])
  obtain ⟨-, h5⟩ := varint_inj hf.code hg.code hcode
  simp only [List.cons.injEq, and_true] at h10
  exact Fields.ext h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- The fields of the preimage for input `i` of a transaction, a type byte, the script code and
the amount of the output spent. -/
def fields (tx : Tx) (i : ℕ) (t : UInt8) (code amount : Bytes) : Fields where
  version := tx.version
  hashPrevouts := hashPrevouts H tx t
  hashSequence := hashSequence H tx t
  outpoint := tx.prevouts[i]?.getD (List.replicate 36 0)
  code := code
  amount := amount
  sequence := tx.sequences[i]?.getD (List.replicate 4 0)
  hashOutputs := hashOutputs H tx i t
  locktime := tx.locktime
  type := t

/-- **The signing preimage of BIP 143.** -/
def preimage (tx : Tx) (i : ℕ) (t : UInt8) (code amount : Bytes) : Bytes :=
  (fields H tx i t code amount).bytes

variable {H}

theorem getD_length {l : List Bytes} {k : ℕ} (h : ∀ p ∈ l, p.length = k) (i : ℕ) :
    (l[i]?.getD (List.replicate k 0)).length = k := by
  cases hi : l[i]? with
  | none => simp
  | some p => simpa using h p (List.mem_of_getElem? hi)

theorem fields_wf (hH : ∀ b, (H b).length = 32) {tx : Tx} (htx : tx.WF) (i : ℕ) (t : UInt8)
    {code amount : Bytes} (hcode : code.length < 2 ^ 32) (hamount : amount.length = 8) :
    (fields H tx i t code amount).WF where
  version := htx.version
  hashPrevouts := by unfold fields hashPrevouts; dsimp only; split_ifs <;> simp [zero32, hH]
  hashSequence := by unfold fields hashSequence; dsimp only; split_ifs <;> simp [zero32, hH]
  outpoint := getD_length htx.prevouts i
  code := hcode
  amount := hamount
  sequence := getD_length htx.sequences i
  hashOutputs := by
    unfold fields hashOutputs; dsimp only
    split
    · exact hH _
    · split
      · exact hH _
      · simp [zero32]
    · simp [zero32]
  locktime := htx.locktime

/-- What is asked of two preimages that are compared: an inner hash of 32 bytes, well-formed
transactions, script codes below 2^32 bytes, amounts of 8 bytes. -/
structure Comparable (H : Bytes → Bytes) (tx tx' : Tx) (code code' amount amount' : Bytes) :
    Prop where
  hash : ∀ b, (H b).length = 32
  tx : tx.WF
  tx' : tx'.WF
  code : code.length < 2 ^ 32
  code' : code'.length < 2 ^ 32
  amount : amount.length = 8
  amount' : amount'.length = 8

/-- **Which preimages are equal.** Two preimages are the same bytes exactly when their ten fields
are the same. -/
theorem preimage_eq_iff {tx tx' : Tx} {code code' amount amount' : Bytes}
    (hc : Comparable H tx tx' code code' amount amount') (i i' : ℕ) (t t' : UInt8) :
    preimage H tx i t code amount = preimage H tx' i' t' code' amount' ↔
      fields H tx i t code amount = fields H tx' i' t' code' amount' :=
  ⟨Fields.bytes_inj (fields_wf hc.hash hc.tx i t hc.code hc.amount)
    (fields_wf hc.hash hc.tx' i' t' hc.code' hc.amount'), fun h => by unfold preimage; rw [h]⟩

/-- Equal preimages have equal script code and equal type. So the two digests of a gate, and the
digests of two gates, never come from one preimage: their script codes are different suffixes of
the script. -/
theorem preimage_code {tx tx' : Tx} {code code' amount amount' : Bytes}
    (hc : Comparable H tx tx' code code' amount amount') {i i' : ℕ} {t t' : UInt8}
    (h : preimage H tx i t code amount = preimage H tx' i' t' code' amount') :
    code = code' ∧ t = t' := by
  have hf := (preimage_eq_iff hc i i' t t').mp h
  exact ⟨congrArg Fields.code hf, congrArg Fields.type hf⟩

/-- Two different byte strings with the same inner hash. -/
def Collision (H : Bytes → Bytes) : Prop := ∃ a b, a ≠ b ∧ H a = H b

/-- **A type of base ALL covers every output.** If a preimage of a type whose base is ALL equals
another preimage, the two transactions have the same list of outputs, or the inner hash has a
collision. -/
theorem preimage_all_outputs {tx tx' : Tx} {code code' amount amount' : Bytes}
    (hc : Comparable H tx tx' code code' amount amount') {i i' : ℕ} {t t' : UInt8}
    (hall : baseOf t = .all)
    (h : preimage H tx i t code amount = preimage H tx' i' t' code' amount') :
    tx.outs = tx'.outs ∨ Collision H := by
  have hf := (preimage_eq_iff hc i i' t t').mp h
  have ht : t = t' := congrArg Fields.type hf
  subst ht
  have ho : hashOutputs H tx i t = hashOutputs H tx' i' t := congrArg Fields.hashOutputs hf
  simp only [hashOutputs, hall] at ho
  by_cases hs : serOuts tx.outs = serOuts tx'.outs
  · exact Or.inl (serOuts_inj hc.tx.outs hc.tx'.outs hs)
  · exact Or.inr ⟨_, _, hs, ho⟩

/-- **A changed payout gives new preimages.** When the outputs of two transactions differ and the
inner hash has no collision, no preimage of a type of base ALL of the one is a preimage of the
other: for no input, no script code and no type. So every digest of every gate that an opening of
type ALL uses comes from a preimage that the other transaction does not have. -/
theorem preimage_ne_of_outputs_ne {tx tx' : Tx} {code code' amount amount' : Bytes}
    (hc : Comparable H tx tx' code code' amount amount') {t : UInt8} (hall : baseOf t = .all)
    (houts : tx.outs ≠ tx'.outs) (hH : ¬Collision H) (i i' : ℕ) (t' : UInt8) :
    preimage H tx i t code amount ≠ preimage H tx' i' t' code' amount' := fun h =>
  (preimage_all_outputs hc hall h).elim houts hH

/-- **A type ALL without ANYONECANPAY covers the transaction.** Equal preimages of that type come
from transactions with the same version, the same outpoints and sequences of all inputs, the same
outputs and the same locktime, or the inner hash has a collision. -/
theorem preimage_all_tx {tx tx' : Tx} {code code' amount amount' : Bytes}
    (hc : Comparable H tx tx' code code' amount amount') {i i' : ℕ} {t t' : UInt8}
    (hall : baseOf t = .all) (hacp : acp t = false)
    (h : preimage H tx i t code amount = preimage H tx' i' t' code' amount') :
    tx = tx' ∨ Collision H := by
  have hf := (preimage_eq_iff hc i i' t t').mp h
  have ht : t = t' := congrArg Fields.type hf
  subst ht
  have hp : hashPrevouts H tx t = hashPrevouts H tx' t := congrArg Fields.hashPrevouts hf
  have hsq : hashSequence H tx t = hashSequence H tx' t := congrArg Fields.hashSequence hf
  simp only [hashPrevouts, hashSequence, hacp, hall, Bool.false_eq_true, if_false, ne_eq,
    not_true_eq_false, or_self] at hp hsq
  by_cases h1 : tx.prevouts.flatten = tx'.prevouts.flatten
  swap
  · exact Or.inr ⟨_, _, h1, hp⟩
  by_cases h2 : tx.sequences.flatten = tx'.sequences.flatten
  swap
  · exact Or.inr ⟨_, _, h2, hsq⟩
  rcases preimage_all_outputs hc hall h with h3 | h3
  swap
  · exact Or.inr h3
  left
  have hv : tx.version = tx'.version := congrArg Fields.version hf
  have hl : tx.locktime = tx'.locktime := congrArg Fields.locktime hf
  have hpre := flatten_inj (by norm_num) hc.tx.prevouts hc.tx'.prevouts h1
  have hseq := flatten_inj (by norm_num) hc.tx.sequences hc.tx'.sequences h2
  cases tx; cases tx'; simp_all

/-- **A type of base SINGLE covers one output.** The preimage for input `i` is the same for two
lists of outputs that agree at index `i`, whatever else they hold. -/
theorem preimage_single (tx : Tx) (outs' : List Out) (i : ℕ) {t : UInt8} (code amount : Bytes)
    (hsingle : baseOf t = .single) (hi : tx.outs[i]? = outs'[i]?) :
    preimage H tx i t code amount = preimage H { tx with outs := outs' } i t code amount := by
  simp only [preimage, fields, hashPrevouts, hashSequence, hashOutputs, hsingle, hi]

/-- **A type of base SINGLE and an input with no output at its index.** The preimage is the same
for every list of outputs that has no output at index `i`: such an input's signatures cover no
output at all. -/
theorem preimage_single_no_output (tx : Tx) (outs' : List Out) (i : ℕ) {t : UInt8}
    (code amount : Bytes) (hsingle : baseOf t = .single) (h : tx.outs.length ≤ i)
    (h' : outs'.length ≤ i) :
    preimage H tx i t code amount = preimage H { tx with outs := outs' } i t code amount :=
  preimage_single tx outs' i code amount hsingle (by
    rw [List.getElem?_eq_none h, List.getElem?_eq_none h'])

/-- **A type of base NONE covers no output.** -/
theorem preimage_none (tx : Tx) (outs' : List Out) (i : ℕ) {t : UInt8} (code amount : Bytes)
    (hnone : baseOf t = .none) :
    preimage H tx i t code amount = preimage H { tx with outs := outs' } i t code amount := by
  simp only [preimage, fields, hashPrevouts, hashSequence, hashOutputs, hnone]

end Gate
