import Introspection.PQSB.ScriptBridge
import Introspection.PQSB.Der

/-! Definitions for Lemma impl of PQSB-legacy in every slot (`LegacyImpl.lean`).

    * `Impl.CoreSig`: Bitcoin Core's encoding rules on the signature checks (v32.1,
      `src/script/interpreter.cpp`). A non-empty signature that is not strict DER fails the
      script (`CheckSignatureEncoding`, lines 211-218, BIP 66, consensus); an empty one, or a key
      that `CPubKey` does not accept (length `GetLen` of its first byte: 33 for `02`, `03`, 65
      for `04`, `06`, `07`; `src/pubkey.h` lines 66-73, 95-102, 191-194), makes the check false
      (`CheckECDSASignature`, lines 1702-1711). `OP_CHECKSIG(VERIFY)` (lines 345-349) and an
      `m`-of-`m` `OP_CHECKMULTISIG(VERIFY)` (lines 1162-1191, every signature against its key in
      order) therefore succeed only on strict DER signatures and such keys. `ScriptBasic.lean`
      takes the checks as arbitrary functions; the theorems of `LegacyImpl.lean` take those that
      obey these rules, as Core's do.
    * The lock after slot 0 in closed form (`Legacy.restC`), with the numbers of the paper
      (Appendix `app:legacy-digests`): `zeta i` is `ζ_i`, `cl i` is `c_i`, `zeta i + 3 t_i + 4`
      is `φ_i`, `zeta i + 3 t_i + 3` is `b_i`, `Cx` is `C`. `LegacyImplForm*.lean` prove that
      `Legacy.restB` writes these opcodes, from the label model of `LegacyImplLabels.lean`.
    * The stack of an accepting run at the start of slot `i` (`Legacy.SlotInv`): the list
      region (`auxTags`: `C_e` above `J_e`, the dummies of the entries `u` taken), the floor,
      the scalar commitments `sc` of vectors 1 to 3 not taken, the `N0 - 1` scalar commitments
      `p0` that slot 0 left, the retained items of the earlier slots (`retOf`: `B0, Σ0`, then
      `B, A, T, Σ` of each slot), then the witness groups of slots `i` to 3.
    * The extraction, a function of the witness alone: the scalar target of slot `i`
      (`Legacy.target`, the position `min(mi, c_i)` of the region) and its list entries
      (`Legacy.es`, from the indices, `listTake`).
    * The certificate (`Legacy.CertOK`): the relation of the paper (`sec:legacy-relation`) for
      the extracted data, with the signature checks at their positions in the script, or the
      alias pair `SHA1(Σ_i) = C_e` at the first slot whose scalar check takes a list
      commitment; `Legacy.certList`, the openings that the game counts.
    * The selector states of a slot (`Legacy.Honest`, `Impl.Doom`, `Legacy.Shift`) and the
      characterization of one selector (`Impl.SelRun`). -/
namespace Introspection.PQSB.Script

namespace Impl

/-! ## Bitcoin Core's encoding rules -/

/-- A key that `CPubKey` accepts: 33 bytes after `02` or `03`, 65 after `04`, `06`, `07`. -/
def IsPubKey (k : Bytes) : Prop :=
  (k.val.length = 33 ∧ ((k.val.headD 0).val = 2 ∨ (k.val.headD 0).val = 3)) ∨
    (k.val.length = 65 ∧ ((k.val.headD 0).val = 4 ∨ (k.val.headD 0).val = 6 ∨
      (k.val.headD 0).val = 7))

/-- Signature checks that obey Core's encoding rules: a check that passes has a strict DER
    signature and a key that `CPubKey` accepts; an `m`-of-`m` multisig that passes has only
    such signatures and keys. -/
structure CoreSig (env : Env) : Prop where
  sig : ∀ pc sig pub, env.sigOk pc sig pub = true → isStrictDer sig.val = true ∧ IsPubKey pub
  ms : ∀ pc sigs keys, sigs.length = keys.length → env.msOk pc sigs keys = true →
    (∀ x ∈ sigs, isStrictDer x.val = true) ∧ ∀ k ∈ keys, IsPubKey k

theorem der_length {l : List Byte} (h : isStrictDer l = true) : 9 ≤ l.length := by
  by_contra hc
  have : l.length < 9 := by omega
  simp [isStrictDer, this] at h

theorem der_head {l : List Byte} (h : isStrictDer l = true) : (l.headD 0).val = 0x30 := by
  have := (isStrictDer_prefix h).1
  cases l <;> simp_all

theorem not_pubKey_of_der {k : Bytes} (h : isStrictDer k.val = true) : ¬ IsPubKey k := by
  have := der_head h
  rintro (⟨-, h2⟩ | ⟨-, h2⟩) <;> omega

theorem IsPubKey.length {k : Bytes} (h : IsPubKey k) : k.val.length = 33 ∨ k.val.length = 65 := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-! ## Stack items -/

/-- Item `k` of a stack (top first), `empty` past its end. -/
def fld (g : Stack) (k : ℕ) : Bytes := g.getD k empty

/-- The number that an item reads as, 0 if it is none or negative. -/
def num (x : Bytes) : ℕ := ((decode x).getD 0).toNat

/-- The floor `0x42` below the list. -/
def floorB : Bytes := Bytes.ofList [byte 0x42]

theorem floorB_length : floorB.val.length = 1 := rfl

/-- The items of the region that a scalar check reaches: a list commitment `C_e`, a dummy
    `J_e`, the floor, a scalar commitment of entry `e`. -/
inductive Item
  | com (e : ℕ)
  | dum (e : ℕ)
  | floor
  | sc (e : ℕ)
  deriving DecidableEq

/-- The list, top first: `C_e` above `J_e`, no `J_e` for the entries `u` already taken. -/
def auxTags (K : ℕ) (u : List ℕ) : List Item :=
  (List.range K).flatMap fun e => .com e :: if e ∈ u then [] else [.dum e]

/-- The list, the floor, then the scalar commitments of the entries `sc`. -/
def region (K : ℕ) (u sc : List ℕ) : List Item := auxTags K u ++ .floor :: sc.map .sc

/-- The state of the extraction before a slot: the list entries `u` taken, the scalar entries
    `sc` of vectors 1 to 3 not taken, in the order of the stack. -/
structure XState where
  u : List ℕ
  sc : List ℕ

/-- What the scalar check of a slot selects: a list commitment (the alias pair), entry `e` of
    the scalars, at index `j` of `XState.sc`, or an item that no accepting run selects. -/
inductive Target
  | alias (e : ℕ)
  | scalar (j e : ℕ)
  | junk

/-- The entry of the list commitment at position `m` of the list (`K` if none). -/
def entryAt (K : ℕ) (u : List ℕ) (m : ℕ) : ℕ :=
  match (auxTags K u)[m]? with
  | some (.com e) => e
  | _ => K

/-- The list entries that selectors `k, k + 1, ...` of a slot take, from their indices `ns`:
    the index `n` of selector `k` names the commitment at position `n - k - 3` of the list
    (above the list: the `k` dummies taken so far, `Σ`, the empty item, and the index). -/
def listTake (K : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | u, k, n :: ns =>
    entryAt K u (n - k - 3) :: listTake K (u ++ [entryAt K u (n - k - 3)]) (k + 1) ns

/-- The indices of the first `k` selectors of a group `g` with `t` selectors (`idx_k'` is item
    `t - 1 - k'`). -/
def idxNums (g : Stack) (t k : ℕ) : List ℕ := (List.range k).map fun k' => num (fld g (t - 1 - k'))

/-- What slot `i` applies to a list opening: `SHA256` then `HASH160`, `HASH160`, `RIPEMD160`. -/
def openHash (H : Point → Answer) : ℕ → Bytes → Bytes
  | 1, x => hash160 H (sha256 H x)
  | 2, x => hash160 H x
  | _, x => ripemd160 H x

theorem run_openOps (env : Env) (pc i : ℕ) (x : Bytes) (s : Stack) :
    run env pc (openOps i) (x :: s) = some (openHash env.H i x :: s) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => rfl

theorem listTake_append (K : ℕ) (u : List ℕ) (k : ℕ) (ns : List ℕ) (n : ℕ) :
    listTake K u k (ns ++ [n]) = listTake K u k ns ++
      [entryAt K (u ++ listTake K u k ns) (n - (k + ns.length) - 3)] := by
  induction ns generalizing u k with
  | nil => simp [listTake]
  | cons m ns ih =>
    simp only [List.cons_append, listTake, ih, List.append_assoc, List.cons_append,
      List.nil_append, List.length_cons]
    congr 4
    omega

theorem idxNums_succ (g : Stack) (t k : ℕ) :
    idxNums g t (k + 1) = idxNums g t k ++ [num (fld g (t - 1 - k))] := by
  simp [idxNums, List.range_succ]

/-- The retained items: the item before the last (Λ's neighbour) has more than 4 bytes, the
    last (Λ) is strict DER, the first is not, and a strict DER item has no 20-byte item just
    above it. -/
def RetOK (ret : Stack) : Prop :=
  (∀ k (hk : k + 1 < ret.length), isStrictDer (ret[k + 1]).val = true →
    (ret[k]).val.length ≠ 20) ∧
  (∀ x, ret.head? = some x → isStrictDer x.val = false) ∧
  isStrictDer (ret.getLastD empty).val = true ∧ 4 < (fld ret (ret.length - 2)).val.length

/-- The top `k + 1` items hold one that is not strict DER: the multisig at the end of the slot
    takes them as signatures, so the run fails there. -/
def Doom (k : ℕ) (s : Stack) : Prop := ∃ x ∈ s.take (k + 1), isStrictDer x.val = false

/-- One selector `<d1> ROLL DUP PICK <d2> ROLL Open_i EQUALVERIFY ROLL` on `s` gives `s'`: the
    item `x1` at depth `d1` is the index `n ≥ 1`; the target is item `n` of `x1 :: s1`
    (`s1`: `s` without `x1`); the opening is item `d2 - 2` of `s1`; its hash is the target; the
    item `n` of `s2` (`s1` without the opening) goes on top. -/
def SelRun (H : Point → Answer) (i d1 d2 : ℕ) (s s' : Stack) : Prop :=
  ∃ n : ℕ, d1 < s.length ∧ decode (fld s d1) = some (n : ℤ) ∧ 1 ≤ n ∧
    d2 - 2 < (s.eraseIdx d1).length ∧ n < ((s.eraseIdx d1).eraseIdx (d2 - 2)).length ∧
    openHash H i (fld (s.eraseIdx d1) (d2 - 2)) = fld (fld s d1 :: s.eraseIdx d1) n ∧
    s' = fld ((s.eraseIdx d1).eraseIdx (d2 - 2)) n ::
      ((s.eraseIdx d1).eraseIdx (d2 - 2)).eraseIdx n

/-! ## The opcodes of a slot, in closed form -/

/-- Selector `k` of a slot with `ζ = ζ_i`, `t` selectors, opening check `Open_i`. -/
def selOpsG (ζ t i k : ℕ) : List Op :=
  [numOp (ζ + t - k), .roll, .dup, .pick, numOp (ζ + 2 * t + 1 - 2 * k), .roll] ++ openOps i ++
    [.equalVerify, .roll]

/-- The `t` selectors of a slot. -/
def listOpsG (ζ t i : ℕ) : List Op := (List.range t).flatMap (selOpsG ζ t i)

/-- The length check of `T`, the keys and the `(t + 2)`-of-`(t + 2)` multisig of a slot. -/
def msOpsG (ζ t D : ℕ) : List Op :=
  [numOp (ζ + t + 3), .pick, .size, numOp D, .equalVerify, numOp (t + 2), numOp (ζ + t + 4),
    .pick] ++ (List.replicate t [numOp (ζ + t + 3), .roll]).flatten ++
  [numOp (ζ + t + 4), .pick, numOp (t + 2), .checkMultiSigVerify]

/-- The scalar check of a slot (`_select_scalar`: `<φ> ROLL <c> MIN ROLL <b> PICK SHA1
    EQUALVERIFY`), then the empty item and the copy of `Σ` (`0 <b> PICK`). -/
def scalarOpsG (φ c b : ℕ) : List Op :=
  [numOp φ, .roll, numOp c, .min, .roll, numOp b, .pick, .sha1, .equalVerify, .push empty,
    numOp b, .pick]

/-- A crossed block: `CODESEPARATOR <C> ROLL <C> ROLL <C+1> ROLL <C+1> ROLL` and two checks,
    the last one `CHECKSIG` in the last block. -/
def crossOps (C : ℕ) (last : Bool) : List Op :=
  [.codeSep, numOp C, .roll, numOp C, .roll, numOp (C + 1), .roll, numOp (C + 1), .roll,
    .checkSigVerify, if last then .checkSig else .checkSigVerify]

end Impl

open Impl

/-! ## The layout -/

namespace Legacy
variable (L : Legacy)

/-- `t_i`, `N_i`, `D_i` as `Legacy.restB` reads them. -/
def ti (i : ℕ) : ℕ := if h : i - 1 < 3 then L.t ⟨i - 1, h⟩ else 0
def Ni (i : ℕ) : ℕ := if h : i < 4 then L.N ⟨i, h⟩ else 0
def Di (i : ℕ) : ℕ := if h : i < 4 then L.D ⟨i, h⟩ else 0

/-- The first scalar entry of vector `i`. -/
def off (i : ℕ) : ℕ := ((List.range i).map L.Ni).sum

theorem off_succ (i : ℕ) : L.off (i + 1) = L.off i + L.Ni i := by
  simp [off, List.range_succ]

/-- `G_i = t_1 + ... + t_(i-1)`. -/
def G (i : ℕ) : ℕ := ((List.range (i - 1)).map fun i' => L.ti (i' + 1)).sum

/-- All list openings, `t_1 + t_2 + t_3`. -/
def tsum : ℕ := L.t 0 + L.t 1 + L.t 2

/-- `ζ_i = U + 2 + 3(i - 1) - G_i` with `U = 2K + S`. -/
def zeta (i : ℕ) : ℕ := 2 * L.K + L.S + 2 + 3 * (i - 1) - L.G i

/-- `c_i = 2K + N_1 + ... + N_i - G_i - (i - 1)`. -/
def cl (i : ℕ) : ℕ := 2 * L.K + (L.off (i + 1) - L.Ni 0) - L.G i - (i - 1)

/-- `C = U + 1 - (t_1 + t_2 + t_3)`. -/
def Cx : ℕ := 2 * L.K + L.S + 1 - L.tsum

/-- The setup of a layout: every vector has a scalar, the list has room for the openings, at
    most 400 entries (as the at-rest theorems), and every `T` has a length other than 20, above
    4 and at most 520 (the displayed layouts: 55, 56, 59). -/
structure Ok : Prop where
  N_pos : ∀ i, 0 < L.N i
  t_le : L.tsum ≤ L.K
  SK : L.S + L.K ≤ 400
  D_ne : ∀ i, L.D i ≠ 20
  D_gt : ∀ i, 4 < L.D i
  D_le : ∀ i, L.D i ≤ 520

/-- Commitment `m` (`empty` past the last). -/
def pAt (p : Fin (L.S + L.K) → Bytes) (m : ℕ) : Bytes :=
  if h : m < L.S + L.K then p ⟨m, h⟩ else empty

/-- Dummy `m` (`empty` past the last). -/
def JAt (J : Fin L.K → Bytes) (m : ℕ) : Bytes := if h : m < L.K then J ⟨m, h⟩ else empty

/-- The bytes of a region item: `C_e` is commitment `S + e`, `J_e` is dummy `e`. -/
def val (p : Fin (L.S + L.K) → Bytes) (J : Fin L.K → Bytes) : Item → Bytes
  | .com e => L.pAt p (L.S + e)
  | .dum e => L.JAt J e
  | .floor => floorB
  | .sc e => L.pAt p e

/-- The stack above the witness groups: region, `p0`, retained items. -/
def Xof (p : Fin (L.S + L.K) → Bytes) (J : Fin L.K → Bytes) (u sc : List ℕ) (p0 ret : Stack) :
    Stack :=
  (region L.K u sc).map (L.val p J) ++ p0 ++ ret

/-- The scalar entries of vectors `a` to `b - 1`, in the order of the stack. -/
def vecs (a b : ℕ) : List ℕ := (List.range (L.off b - L.off a)).map (L.off a + ·)

/-- The first scalar entry of the vectors does not decrease with the vector. -/
theorem off_mono {a b : ℕ} (h : a ≤ b) : L.off a ≤ L.off b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [off_succ]; omega

/-- The entries of vectors `a` to `b - 1` and then `b` to `c - 1` are those of `a` to `c - 1`. -/
theorem vecs_append {a b c : ℕ} (hab : L.off a ≤ L.off b) (hbc : L.off b ≤ L.off c) :
    L.vecs a b ++ L.vecs b c = L.vecs a c := by
  unfold vecs
  rw [show L.off c - L.off a = (L.off b - L.off a) + (L.off c - L.off b) by omega,
    List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  omega

theorem length_vecs (a b : ℕ) : (L.vecs a b).length = L.off b - L.off a := by
  simp [vecs]

/-- The items that the lock pushes after slot 0, top first. -/
def pushItems (p : Fin (L.S + L.K) → Bytes) (J : Fin L.K → Bytes) : Stack :=
  (region L.K [] (L.vecs 1 4)).map (L.val p J)

/-- The block of slot `i` (1 to 3). -/
def repC (i : ℕ) : List Op :=
  scalarOpsG (L.zeta i + 3 * L.ti i + 4) (L.cl i) (L.zeta i + 3 * L.ti i + 3) ++
    listOpsG (L.zeta i) (L.ti i) i ++ msOpsG (L.zeta i) (L.ti i) (L.Di i)

/-- The crossed block of slot `i` (1 to 3). -/
def crossC (i : ℕ) : List Op := crossOps L.Cx (decide (i = 3))

/-- The lock after slot 0 in closed form (paper, Appendix `app:legacy-digests`). -/
def restC (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) : List Op :=
  pushes (L.pushItems p J) ++ L.repC 1 ++ L.repC 2 ++ L.repC 3 ++ L.crossC 1 ++ L.crossC 2 ++
    L.crossC 3

/-- The position of the first opcode of slot `i`'s block (1 to 3), and of the crossed blocks
    (`i = 4`). -/
def pcRep (i : ℕ) : ℕ :=
  L.N 0 + 29 + (2 * L.K + 1 + (L.off 4 - L.off 1)) +
    ((List.range (i - 1)).map fun a => (L.repC (a + 1)).length).sum

/-! ## The witness -/

/-- Item of the witness where the group of slot `i` (1 to 3) starts: after slot 0's six. -/
def grpStart (i : ℕ) : ℕ := ((List.range (i - 1)).map fun a => 3 * L.ti (a + 1) + 5).sum + 6

/-- The group of slot `i`, top first: `idx_(t-1) .. idx_0`, `open_(t-1) .. open_0`,
    `pub_(t-1) .. pub_0`, `B, A, T, Σ, mi`. -/
def grp (w : Stack) (i : ℕ) : Stack := (w.drop (L.grpStart i)).take (3 * L.ti i + 5)

/-- The groups of slots `i` to 3. -/
def rest (w : Stack) (i : ℕ) : Stack := w.drop (L.grpStart i)

/-- `B, A, T, Σ` of slot `i`, which the slot leaves on the stack. -/
def kept (w : Stack) (i : ℕ) : Stack :=
  [fld (L.grp w i) (3 * L.ti i), fld (L.grp w i) (3 * L.ti i + 1),
    fld (L.grp w i) (3 * L.ti i + 2), fld (L.grp w i) (3 * L.ti i + 3)]

/-- The retained items before slot `i`: `B0, Σ0`, then `kept` of slots 1 to `i - 1`. -/
def retOf (w : Stack) (i : ℕ) : Stack :=
  [fld w 3, fld w 4] ++ (List.range (i - 1)).flatMap fun a => L.kept w (a + 1)

/-! ## The extraction -/

/-- Before slot 1: no list entry taken, all scalar entries of vectors 1 to 3. -/
def st1 : XState := ⟨[], L.vecs 1 4⟩

/-- The scalar target of slot `i`: position `min(mi, c_i)` of the region. -/
def target (w : Stack) (st : XState) (i : ℕ) : Target :=
  match (region L.K st.u st.sc)[min (num (fld (L.grp w i) (3 * L.ti i + 4))) (L.cl i)]? with
  | some (.com e) => .alias e
  | some (.sc e) =>
    .scalar (min (num (fld (L.grp w i) (3 * L.ti i + 4))) (L.cl i) -
      (auxTags L.K st.u).length - 1) e
  | _ => .junk

/-- The list entries of slot `i`, in the order of its selectors. -/
def es (w : Stack) (st : XState) (i : ℕ) : List ℕ :=
  listTake L.K st.u 0 (idxNums (L.grp w i) (L.ti i) (L.ti i))

/-- The state after slot `i`. -/
def next (w : Stack) (st : XState) (i : ℕ) : XState :=
  match L.target w st i with
  | .scalar j _ => ⟨st.u ++ L.es w st i, st.sc.eraseIdx j⟩
  | _ => st

/-- Slot 0's scalar entry: `min(mi, N0 - 1)`. -/
def j0 (w : Stack) : ℕ := min (num (fld w 5)) (L.Ni 0 - 1)

/-! ## The certificate -/

/-- Slot 0 (paper, `lem:impl`): the stack has `items` items, the index is a number at least 0,
    `SHA1(Σ0)` is scalar commitment `j0`, `|T0| = D0`, and the five signature checks of the
    prefix pass (co-signature at 4, `(Σ0, A0)` at 8, `(T0, B0)` at 15, `(T0, A0)` at 17,
    `(Σ0, B0)` at 19). -/
def Slot0OK (pub : Bytes) (p : Fin (L.S + L.K) → Bytes) (env : Env) (w : Stack) : Prop :=
  w.length = L.items ∧ (∃ z : ℤ, decode (fld w 5) = some z ∧ 0 ≤ z) ∧
    sha1 env.H (fld w 4) = L.pAt p (L.j0 w) ∧ (fld w 2).val.length = L.Di 0 ∧
    env.sigOk 4 (fld w 0) pub = true ∧ env.sigOk 8 (fld w 4) (fld w 1) = true ∧
    env.sigOk 15 (fld w 2) (fld w 3) = true ∧ env.sigOk 17 (fld w 2) (fld w 1) = true ∧
    env.sigOk 19 (fld w 4) (fld w 3) = true

/-- Slot `i` in the ordinary case, scalar entry `e`: `e` is in vectors 1 to `i`, `SHA1(Σ_i)`
    is its commitment, the `t_i` list entries are new and distinct, `Open_i` of each opening is
    its commitment, `|T_i| = D_i`, and the multisig at the end of the block passes on
    `T_i, J_e.., Σ_i` and `B_i, pub.., A_i`. -/
def OrdOK (p : Fin (L.S + L.K) → Bytes) (J : Fin L.K → Bytes) (env : Env) (w : Stack)
    (st : XState) (i pc e : ℕ) : Prop :=
  e ∈ L.vecs 1 (i + 1) ∧
    sha1 env.H (fld (L.grp w i) (3 * L.ti i + 3)) = L.pAt p e ∧
    (L.es w st i).length = L.ti i ∧ (∀ x ∈ L.es w st i, x < L.K ∧ x ∉ st.u) ∧
    (L.es w st i).Nodup ∧
    (List.range (L.ti i)).map (fun k => openHash env.H i (fld (L.grp w i) (2 * L.ti i - 1 - k))) =
      (L.es w st i).map (fun x => L.pAt p (L.S + x)) ∧
    (fld (L.grp w i) (3 * L.ti i + 2)).val.length = L.Di i ∧
    env.msOk (pc + (L.repC i).length - 1)
      (fld (L.grp w i) (3 * L.ti i + 2) :: (L.es w st i).reverse.map (L.JAt J) ++
        [fld (L.grp w i) (3 * L.ti i + 3)])
      (fld (L.grp w i) (3 * L.ti i) :: ((L.grp w i).drop (2 * L.ti i)).take (L.ti i) ++
        [fld (L.grp w i) (3 * L.ti i + 1)]) = true

/-- Slot `i` (1 to 3) of the extraction from the state `st`, its block at `pc`: the alias pair
    and stop, or the ordinary case and `k` of the next state. -/
def SlotOK (p : Fin (L.S + L.K) → Bytes) (J : Fin L.K → Bytes) (env : Env) (w : Stack)
    (i pc : ℕ) (st : XState) (k : XState → Prop) : Prop :=
  match L.target w st i with
  | .alias e => e < L.K ∧ sha1 env.H (fld (L.grp w i) (3 * L.ti i + 3)) = L.pAt p (L.S + e)
  | .scalar _ e => L.OrdOK p J env w st i pc e ∧ k (L.next w st i)
  | .junk => False

theorem SlotOK.mono {p : Fin (L.S + L.K) → Bytes} {J : Fin L.K → Bytes} {env : Env}
    {w : Stack} {i pc : ℕ} {st : XState} {k k' : XState → Prop}
    (h : L.SlotOK p J env w i pc st k) (hk : ∀ st', k st' → k' st') :
    L.SlotOK p J env w i pc st k' := by
  unfold SlotOK at h ⊢
  split at h
  · exact h
  · exact ⟨h.1, hk _ h.2⟩
  · exact h

/-- The crossed blocks at `pc`: `(Σ_i, B_i)` and `(T_i, A_i)` for `i = 1, 2, 3`. -/
def CrossOK (env : Env) (w : Stack) (pc : ℕ) : Prop :=
  ∀ i ∈ [1, 2, 3],
    env.sigOk (pc + 11 * (i - 1) + 9) (fld (L.grp w i) (3 * L.ti i + 3))
      (fld (L.grp w i) (3 * L.ti i)) = true ∧
    env.sigOk (pc + 11 * (i - 1) + 10) (fld (L.grp w i) (3 * L.ti i + 2))
      (fld (L.grp w i) (3 * L.ti i + 1)) = true

/-- Lemma impl's certificate for the witness `w`: slot 0, then slots 1 to 3 until a scalar check
    takes a list commitment, then the crossed blocks. -/
def CertOK (pub : Bytes) (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) (env : Env)
    (w : Stack) : Prop :=
  L.Slot0OK pub p env w ∧
    L.SlotOK p J env w 1 (L.pcRep 1) L.st1 fun st2 =>
      L.SlotOK p J env w 2 (L.pcRep 2) st2 fun st3 =>
        L.SlotOK p J env w 3 (L.pcRep 3) st3 fun _ => L.CrossOK env w (L.pcRep 4)

/-- Slot 0's opening as `((entry, depth), opening)`. -/
def op0 (w : Stack) : (ℕ × ℕ) × Bytes := ((L.j0 w, 0), fld w 4)

/-- The openings of slot `i` from the state `st`, then `k` of the next state: the alias pair at
    the depth of the commitment (3) and stop, or the scalar opening (depth 0) and the list
    openings (depth `i - 1`). -/
def slotList (w : Stack) (i : ℕ) (st : XState) (k : XState → List ((ℕ × ℕ) × Bytes)) :
    List ((ℕ × ℕ) × Bytes) :=
  match L.target w st i with
  | .alias e => [((L.S + e, 3), fld (L.grp w i) (3 * L.ti i + 3))]
  | .scalar _ e =>
    ((e, 0), fld (L.grp w i) (3 * L.ti i + 3)) ::
      ((L.es w st i).zip ((List.range (L.ti i)).map fun k =>
          fld (L.grp w i) (2 * L.ti i - 1 - k))).map (fun x => ((L.S + x.1, i - 1), x.2)) ++
      k (L.next w st i)
  | .junk => []

/-- The openings of slots 1 to 3 that the extraction finds. -/
def certList (w : Stack) : List ((ℕ × ℕ) × Bytes) :=
  L.slotList w 1 L.st1 fun st2 => L.slotList w 2 st2 fun st3 => L.slotList w 3 st3 fun _ => []

/-! ## The stack at the start of a slot -/

/-- The scalar entries `sc` before slot `i`: those of vectors 1 to `i` not taken by slots 1 to
    `i - 1`, then vectors `i + 1` to 3. -/
def ScOK (i : ℕ) (sc : List ℕ) : Prop :=
  ∃ l1, sc = l1 ++ L.vecs (i + 1) 4 ∧ l1.Sublist (L.vecs 1 (i + 1)) ∧
    l1.length = L.off (i + 1) - L.Ni 0 - (i - 1)

/-- The stack `s` at the start of slot `i` (1 to 3; 4 = before the crossed blocks). -/
def SlotInv (p : Fin (L.S + L.K) → Bytes) (J : Fin L.K → Bytes) (w p0 : Stack) (st : XState)
    (i : ℕ) (s : Stack) : Prop :=
  s = L.Xof p J st.u st.sc p0 (L.retOf w i) ++ L.rest w i ∧ w.length = L.items ∧
    st.u.Nodup ∧ (∀ e ∈ st.u, e < L.K) ∧ st.u.length = L.G i ∧ L.ScOK i st.sc ∧
    p0.length = L.Ni 0 - 1 ∧ (∀ x ∈ p0, isStrictDer x.val = false) ∧ RetOK (L.retOf w i)

/-- In the stack above the groups, a strict DER item `n + 1` below a 20-byte item `n` is a dummy
    `J_e` below its commitment `C_e`; taking it out leaves the region with `e` taken. -/
def AdjProp (p : Fin (L.S + L.K) → Bytes) (J : Fin L.K → Bytes) (sc : List ℕ) (p0 ret : Stack) :
    Prop :=
  ∀ (u : List ℕ) (n : ℕ) (hn : n + 1 < (L.Xof p J u sc p0 ret).length),
    isStrictDer ((L.Xof p J u sc p0 ret)[n + 1]).val = true →
    ((L.Xof p J u sc p0 ret)[n]).val.length = 20 →
    ∃ e, e < L.K ∧ e ∉ u ∧ (auxTags L.K u)[n]? = some (.com e) ∧
      (auxTags L.K u)[n + 1]? = some (.dum e) ∧
      (L.Xof p J u sc p0 ret).eraseIdx (n + 1) = L.Xof p J (u ++ [e]) sc p0 ret

/-! ## The selectors of a slot -/

/-- After `k` of the selectors of slot `i`, every one took a dummy `J_e` below its commitment
    `C_e`, at the position that its index names, and `Open_i` of its opening is `C_e`. Above:
    the dummies taken, `σ` (the copy of `Σ_i`), the empty item, the region with the entries
    taken; below: the indices and openings left in the group `g` (without `mi`), the keys and
    `B, A, T, Σ`, then the later groups `R`. -/
def Honest (p : Fin (L.S + L.K) → Bytes) (J : Fin L.K → Bytes) (i : ℕ) (u sc : List ℕ)
    (p0 ret g R : Stack) (σ : Bytes) (H : Point → Answer) (k : ℕ) (s : Stack) : Prop :=
  (listTake L.K u 0 (idxNums g (L.ti i) k)).length = k ∧
    (∀ e ∈ listTake L.K u 0 (idxNums g (L.ti i) k), e < L.K ∧ e ∉ u) ∧
    (listTake L.K u 0 (idxNums g (L.ti i) k)).Nodup ∧
    (List.range k).map (fun k' => openHash H i (fld g (2 * L.ti i - 1 - k'))) =
      (listTake L.K u 0 (idxNums g (L.ti i) k)).map (fun e => L.pAt p (L.S + e)) ∧
    (L.Xof p J (u ++ listTake L.K u 0 (idxNums g (L.ti i) k)) sc p0 ret).length + k =
      (L.Xof p J u sc p0 ret).length ∧
    s = (listTake L.K u 0 (idxNums g (L.ti i) k)).reverse.map (L.JAt J) ++ σ :: empty ::
      L.Xof p J (u ++ listTake L.K u 0 (idxNums g (L.ti i) k)) sc p0 ret ++
      g.take (L.ti i - k) ++ (g.drop (L.ti i)).take (L.ti i - k) ++ g.drop (2 * L.ti i) ++ R

/-- After `k` selectors, `r ≥ 1` of them took a witness item from below `Λ` and all took
    strict DER items: `Λ` (the last retained item) is at depth `ζ_i + r`. -/
def Shift (p : Fin (L.S + L.K) → Bytes) (J : Fin L.K → Bytes) (i : ℕ) (u sc : List ℕ)
    (p0 ret : Stack) (σ : Bytes) (k : ℕ) (s : Stack) : Prop :=
  ∃ (Zs : Stack) (es : List ℕ) (r : ℕ) (Bl : Stack), 1 ≤ r ∧ r ≤ k ∧ k + r ≤ L.ti i + 1 ∧
    Zs.length = k ∧ (∀ x ∈ Zs, isStrictDer x.val = true) ∧
    (Zs ++ σ :: empty :: L.Xof p J (u ++ es) sc p0 ret).length = L.zeta i + 1 + r ∧
    s = Zs ++ σ :: empty :: L.Xof p J (u ++ es) sc p0 ret ++ Bl

theorem length_auxTags_nil (K : ℕ) : (auxTags K []).length = 2 * K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [auxTags, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    simp
    omega

theorem length_auxTags_add (K : ℕ) (u : List ℕ) :
    (auxTags K u).length + ((List.range K).filter fun e => decide (e ∈ u)).length = 2 * K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have e1 : auxTags (K + 1) u = auxTags K u ++ (.com K :: if K ∈ u then [] else [.dum K]) := by
      simp [auxTags, List.range_succ]
    have e2 : (List.range (K + 1)).filter (fun e => decide (e ∈ u)) =
        (List.range K).filter (fun e => decide (e ∈ u)) ++ (if K ∈ u then [K] else []) := by
      rw [List.range_succ, List.filter_append]
      split_ifs with h <;> simp [h]
    rw [e1, e2]
    split_ifs <;> simp <;> omega

/-- The list has `2K - |u|` items when the entries `u` taken are distinct entries. -/
theorem length_auxTags {K : ℕ} {u : List ℕ} (hu : u.Nodup) (hK : ∀ e ∈ u, e < K) :
    (auxTags K u).length = 2 * K - u.length := by
  have hp : ((List.range K).filter fun e => decide (e ∈ u)).Perm u :=
    (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hu).mpr fun a => by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hK a h, h⟩⟩
  have := length_auxTags_add K u
  rw [hp.length_eq] at this
  omega

theorem pAt_der {p : Fin (L.S + L.K) → Bytes} (hpd : ∀ e, isStrictDer (p e).val = false)
    (m : ℕ) : isStrictDer (L.pAt p m).val = false := by
  unfold pAt
  split_ifs
  · exact hpd _
  · simp [isStrictDer, empty]

theorem JAt_length {J : Fin L.K → Bytes} (hJ : ∀ e, (J e).val.length ≠ 20) (m : ℕ) :
    (L.JAt J m).val.length ≠ 20 := by
  unfold JAt
  split_ifs
  · exact hJ _
  · simp [empty]

/-- The first opcode of slot 1's block. -/
theorem pcRep_one (pub : Bytes) (J : Fin L.K → Bytes) (p : Fin (L.S + L.K) → Bytes) :
    (legacyPrefix L.items (L.D 0) pub (L.P0 p)).length + (pushes (L.pushItems p J)).length =
      L.pcRep 1 := by
  simp [legacyPrefix, pushes, pushItems, region, length_auxTags_nil, vecs, pcRep]
  omega

theorem pcRep_succ {i : ℕ} (hi : 1 ≤ i) : L.pcRep (i + 1) = L.pcRep i + (L.repC i).length := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [pcRep, List.range_succ]
  omega

end Legacy

end Introspection.PQSB.Script
