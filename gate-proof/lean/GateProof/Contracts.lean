/-
The contracts with Bitcoin Core that the proof takes as given, each as one hypothesis with a name.

The model does not contain Bitcoin Core. Where a theorem speaks of a signature check, of the
length of a signature or of a number on the stack, it speaks of the model's `CheckSig`, of
`parseSig` and of `ofNum` and `numOf`. Three statements connect these to what Bitcoin Core does,
since the pool lock a fourth, since the P2WSH lock without a clamp a fifth, on `parseKey`, and
since the lock with pins a sixth, on `OP_HASH160` and `OP_RIPEMD160`.
They are assumptions. Nothing in Lean proves them, and a reader who checks the proof against
Bitcoin Core checks these. `gate-proof/check/` tests them on cases; a test is not a proof.

* `CurveContract`: a signature that the curve library accepts satisfies the signature equation
  for that key and digest.
* `LengthContract`: the length of a signature is that of the bytes given. The check uses the
  lower form of the second number; `lower_form` says that this changes no verdict in the model.
* `NumberContract`: a number of at most four bytes comes back from its encoding. `NumberBytes`
  is its companion for the parser: a number that the script pushes is the bytes of that number.
* `LongNumberContract`, added for the pool lock with clamps left out: an item of more than four
  bytes is no number. `bpoollock_sound_long` is that lock's statement under it.
* `KeyLengthContract`, added for the P2WSH lock without a clamp (`NoClamp.lean`): a key that
  parses has 33 or 65 bytes. `npoollock_sound_contracts` is that lock's statement under it and
  contract 4.
* `Hash160Contract`, added for the lock with pins (`PinsCases.lean`): `OP_HASH160` is
  `OP_RIPEMD160` after `OP_SHA256`. The script of that lock does not run `OP_SHA256`; the contract
  ties the model's `hash160` to the `rip` with which its picks run, and is used where a tag that is
  `SHA256` of an opening is compared with that opening's commitment.

Each theorem that needs one of them takes it as a hypothesis. `xlock_cases_named` and
`parsed_lock_runs` restate two theorems with the hypotheses under these names.
-/
import GateProof.XCases
import GateProof.XParse
import GateProof.PoolBanked

namespace Gate

open scoped Classical

variable {n : ℕ} [Fact n.Prime] {Ty : Type}

/-! ### Contract 1: the curve -/

/-- **Contract 1.** `core sep sig key` stands for: Bitcoin Core's `OP_CHECKSIG` succeeds on the
signature bytes `sig` and the key bytes `key`, when the script code starts at byte `sep`. The
contract says that then the bytes are a signature `(r, s)` with a type and a key `Q`, and the
signature equation holds for that key and for the digest of that script code and type: `r` and
`s` are not zero, and the first number of `(z / s) G + (r / s) Q` is `r`.

It rests on libsecp256k1 (`secp256k1_ecdsa_verify` after `secp256k1_ecdsa_signature_normalize`),
on Bitcoin Core's parsing of signatures and keys, and on BIP 143 for the digest. In the theorems
`CheckSig` is only ever something that follows from a run that went through: a failed check ends
the run. So a check that implies `CheckSig` gives the same conclusions. That last step is an
argument about the shape of the theorems and is not itself a theorem here. -/
def CurveContract (E : Env n Ty) (core : ℕ → Bytes → Bytes → Prop) : Prop :=
  ∀ sep sig key, core sep sig key → CheckSig E sep sig key

/-- What contract 1 gives, written out: the signature equation. -/
theorem CurveContract.equation {E : Env n Ty} {core : ℕ → Bytes → Bytes → Prop}
    (h : CurveContract E core) {sep : ℕ} {sig key : Bytes} (hc : core sep sig key) :
    ∃ r s τ Q, E.parseSig sig = some (r, s, τ) ∧ E.parseKey key = some Q ∧
      Verify E.fn Q (E.digest sep τ) r s :=
  h sep sig key hc

/-! ### Contract 2: the length -/

/-- **Contract 2.** The bytes of a signature that parses have the length of its two numbers as
they stand in the bytes: 6 bytes of framing, the numbers in their shortest form, and the type
byte. It rests on the strict encoding that Bitcoin Core asks of every signature (BIP 66): one
string of bytes for each pair of numbers and type. The length test of a gate, `OP_SIZE`, sees
these bytes. -/
def LengthContract (E : Env n Ty) : Prop :=
  ∀ b r s τ, E.parseSig b = some (r, s, τ) → r ≠ 0 → s ≠ 0 → b.length = sigLen r.val s.val

/-- **The check uses the lower form.** The curve library replaces the second number `s` by
`n - s` when that is the smaller, and then verifies. In the model this changes no verdict: a
signature verifies with `-s` exactly when it verifies with `s`, for a curve on which a point and
its negative have the same first number. So the length is that of the bytes given (contract 2),
while the verdict is that of either form. -/
theorem lower_form (E : Env n Ty) (hneg : ∀ N, E.fn (-N) = E.fn N) (Q z r s : ZMod n) :
    Verify E.fn Q z r (-s) ↔ Verify E.fn Q z r s :=
  verify_neg_s hneg Q z r s

/-! ### Contract 3: numbers -/

/-- **Contract 3.** A number below 2^31, which Bitcoin Core reads from at most four bytes, comes
back from its encoding. The script's `OP_PICK`, `OP_ROLL`, `OP_MIN`, `OP_LESSTHANOREQUAL` and
`OP_SIZE` read and write such numbers. The model carries this as a field of its environment. -/
def NumberContract (E : Env n Ty) : Prop := ∀ k, k < 2 ^ 31 → E.numOf (E.ofNum k) = some k

omit [Fact n.Prime] in
theorem Env.numberContract (E : Env n Ty) : NumberContract E := E.numOf_ofNum

/-- The companion of contract 3 for the parser: a number that the script pushes is, on the
stack, the bytes of that number in their shortest form. Bitcoin Core's `OP_1` to `OP_16` and its
`OP_SIZE` push that form. -/
def NumberBytes (E : Env n Ty) : Prop := ∀ k, E.ofNum k = numBytes k

/-! ### Contract 4: an item of more than four bytes is no number -/

/-- **Contract 4.** An item of more than four bytes is not read as a number: an instruction that
takes a number from the stack fails on it. In Bitcoin Core this is the size limit of
`CScriptNum`, four bytes, which `OP_ROLL`, `OP_PICK` and `OP_MIN` apply to what they read. It is
a rule of consensus and does not depend on the relay rules. It is not one of the first three
contracts: contract 3 says that a small number comes back, and nothing there says that a long
item fails. The pool lock with clamps left out is the first statement that needs it. -/
def LongNumberContract (E : Env n Ty) : Prop := ∀ b : Bytes, 4 < b.length → E.numOf b = none

/-- **The lock with two banks and the clamp at the last pick only, under contract 4.** Every
commitment of the script has more than four bytes; on chain it has 20. Then `bpoollock_sound`
holds as it stands. -/
theorem bpoollock_sound_long (E : Env n Ty) (hlong : LongNumberContract E) (L : BPoolLock)
    (hL : L.Valid) (h20 : ∀ c ∈ L.hi ++ L.lo ++ L.common, 4 < c.length) (w : List Bytes)
    (hacc : BPoolLockAccepts E L w) :
    ∃ sel w' idx left rs last sepEnd, w = sel :: w' ∧ w' = idx ++ (flat rs ++ [last]) ∧
      idx.length = L.gates.length ∧
      ((rs.map fun r => E.hash160 r.H) ++ left).Perm (L.active (E.truthy sel)) ∧
      PGatesRun E L.gatesOff 0 L.gates rs sepEnd ∧ CheckSig E sepEnd last L.fresh :=
  bpoollock_sound E L hL (fun _ c hc => hlong c (h20 c hc)) w hacc

/-! ### Contract 5: a key has 33 or 65 bytes -/

/-- **Contract 5.** A key that parses has 33 or 65 bytes. In Bitcoin Core, `OP_CHECKSIG` builds a
`CPubKey` from the key's bytes (`GenericTransactionSignatureChecker::CheckECDSASignature`, then
`CPubKey::IsValid`). `CPubKey::Set` takes the length from the first byte, `GetLen`: 33 for `02` and
`03`, 65 for `04`, `06` and `07`, and none for any other byte. Bytes of another length make the key
invalid, and the check is false. It is a rule of consensus. The relay rules ask more (a compressed
key in SegWit), and nothing here uses them. The model reads a key with `parseKey`; the contract says
that the model's environment, like Bitcoin Core, reads no key from bytes of another length. -/
def KeyLengthContract (E : Env n Ty) : Prop :=
  ∀ b Q, E.parseKey b = some Q → b.length = 33 ∨ b.length = 65

omit [Fact n.Prime] in
/-- Under contract 5, bytes of neither length are no key. -/
theorem KeyLengthContract.none_of_len {E : Env n Ty} (h : KeyLengthContract E) {b : Bytes}
    (h33 : b.length ≠ 33) (h65 : b.length ≠ 65) : E.parseKey b = none := by
  cases hk : E.parseKey b with
  | none => rfl
  | some Q => rcases h b Q hk with h1 | h1 <;> contradiction

omit [Fact n.Prime] in
/-- Under contract 5, a commitment of 20 bytes is no key. -/
theorem KeyLengthContract.none_20 {E : Env n Ty} (h : KeyLengthContract E) {b : Bytes}
    (h20 : b.length = 20) : E.parseKey b = none :=
  h.none_of_len (by omega) (by omega)

/-! ### Contract 6: HASH160 is RIPEMD160 after SHA256 -/

/-- **Contract 6.** `OP_HASH160` of an item is `OP_RIPEMD160` of `OP_SHA256` of it. In Bitcoin
Core `OP_HASH160` runs `CHash160`, which is `CRIPEMD160` over `CSHA256`; `OP_RIPEMD160` runs
`CRIPEMD160` alone and `OP_SHA256` `CSHA256` alone. `rip` is the function with which the model
runs `OP_RIPEMD160` (`Pins.lean`), `sha` the one that `OP_SHA256` would run. A rule of consensus.
The model's `hash160` is a field of its environment; the contract says it is `rip ∘ sha`. -/
def Hash160Contract (E : Env n Ty) (rip sha : Bytes → Bytes) : Prop :=
  ∀ b, E.hash160 b = rip (sha b)

/-! ### Two theorems with the contracts by name -/

/-- `xlock_cases`, with the length contract under its name. -/
theorem xlock_cases_named (E : Env n Ty) (dig : Bytes → Ty → ZMod n) (L : XLock) (hL : L.Valid)
    (hdig : ∀ pos τ, E.digest pos τ = dig (L.bytes.drop pos) τ) (hlen : LengthContract E)
    (S : ∀ g, XSetup E g) (secS : Bytes → Bytes)
    (hsecS : ∀ t k, L.sched = some (t, k) → ∀ a ∈ t.items, E.hash160 (secS a.1) = a.1)
    (hcaps : ∀ t k, L.sched = some (t, k) → ∀ a ∈ t.items, ∀ c ∈ a.2, c < 2 ^ 31)
    (shown : Option (Bytes × List ℕ)) (stack : List Bytes) (hacc : XLockAccepts E L stack) :
    ∃ sc rs, SchedCases E secS shown sc ∧
      List.Forall₂ (fun g r => XCase1 E dig L.bytes (S g) r ∨ XCase2 E (S g) r ∨ XCase3 E (S g) r)
        L.gates rs ∧
      (∀ a u, sc = some (a, u) → altCaps L.gates rs <+: a.2) ∧
      (sc = none → altCaps L.gates rs = []) :=
  xlock_cases E dig L hL hdig hlen S secS hsecS hcaps shown stack hacc

/-- **A lock given as bytes.** If the parser reads the bytes `b` as the form of the lock `L`,
then `b` is the script of `L`, and the script that the parser returned runs as `L.prog` does,
from every state. So what is proved of `L` holds of the script that was read from `b`. -/
theorem parsed_lock_runs (E : Env n Ty) (hnum : NumberBytes E) (L : XLock) (b : Bytes) (P : Prog)
    (hparse : parse b = some P) (hsame : P = L.prog.norm) :
    L.bytes = b ∧ ∀ off st, xrun E P off st = xrun E L.prog off st := by
  subst hsame
  exact ⟨parse_eq_norm_bytes hparse, fun off st => xrun_norm E hnum L.prog off st⟩

end Gate
