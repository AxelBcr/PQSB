import Introspection.PQSB.Bytes
import Introspection.Malleable.Chain.FavBasic

/-! The messages that `draw` in `g0/src/pqv.c` of favilla-key (commit `09174b0`) hashes with
    HMAC-SHA512 under the root, and the split of a 64-byte HMAC output into its two halves.

    `draw` (lines 185 to 195) hashes the 17-byte string `tag | index | level | item | ctr`
    (lines 186 to 191), with the 32-bit numbers big-endian: `pqvBytes` of a `PqvMsg`, `be32`
    (`be32_val`: byte `i` is `n >> 8·(3 - i)`). The encoding is injective (`pqvBytes_injective`).
    The scalar items of a vault are the messages `"scal" | index | level | j | ctr` (line 231,
    `scalMsg`); the other items are given by their messages (`itemMsg`), injective when those are
    distinct and differ from the scalar messages (`itemMsg_injective`). For the KEY's own other
    items (`Fin 79 ⊕ Fin 66`: the permutation items and the tries of the co-signature key) the
    messages are `keyMsgI`, `"perm" | index | level | i | 0` (line 224) and
    `"ckey" | index | level | 0 | c` (line 248), which satisfy these hypotheses
    (`keyMsgI_injective`, `keyMsgI_ne_scalMsg`). `hmacSplit` reads a 64-byte output as its first
    and its last 32 bytes; the try is the first (line 193, `hmacSplit_fst`).

    `scripts/pqv_conformance.py` evaluates `pqvBytes (itemMsg index level (keyMsgI index level) j)`
    for every item `j` of the KEY and compares them, byte for byte, with the messages that the
    code passes to `hmac_sha512` under the root on test vaults. -/
namespace Introspection.PQSB
open Introspection.Malleable.Chain.Fav

/-- An output of HMAC-SHA512: 64 bytes. -/
abbrev Hmac64 := Fin 64 → Byte

/-- The 64 bytes of an HMAC-SHA512 output as its first and its last 32 bytes. -/
def hmacSplit : Hmac64 ≃ Answer × Answer :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Byte)).trans
    (Equiv.sumArrowEquivProdArrow (Fin 32) (Fin 32) Byte)

/-- The first component of `hmacSplit` is the first 32 bytes (`memcpy(out, h, 32)`). -/
theorem hmacSplit_fst (h : Hmac64) : (hmacSplit h).1 = fun i => h (Fin.castAdd 32 i) := rfl

/-- The second component of `hmacSplit` is the last 32 bytes. -/
theorem hmacSplit_snd (h : Hmac64) : (hmacSplit h).2 = fun i => h (Fin.natAdd 32 i) := rfl

/-- The message of a try in `draw`: the tag, the vault index, the level, the item and the
    counter. -/
structure PqvMsg where
  tag : Fin 4 → Byte
  index : Fin (2 ^ 32)
  level : Byte
  item : Fin (2 ^ 32)
  ctr : Fin (2 ^ 32)

/-- A 32-bit number as four bytes, big-endian: byte `i` is `n >> 8·(3 - i)` (`be32_val`). -/
def be32 (n : Fin (2 ^ 32)) : Fin 4 → Byte :=
  fun i => finFunctionFinEquiv.symm (Fin.cast (by norm_num) n) (Fin.rev i)

theorem be32_val (n : Fin (2 ^ 32)) (i : Fin 4) :
    (be32 n i : ℕ) = n / 256 ^ (3 - (i : ℕ)) % 256 := by
  simp only [be32, finFunctionFinEquiv_symm_apply_val, Fin.val_rev, Fin.val_cast]
  congr 3
  omega

theorem be32_injective : Function.Injective be32 := by
  intro n n' h
  have h' : finFunctionFinEquiv.symm (Fin.cast (by norm_num) n : Fin (256 ^ 4)) =
      finFunctionFinEquiv.symm (Fin.cast (by norm_num) n' : Fin (256 ^ 4)) :=
    funext fun i => by simpa [be32] using congrFun h (Fin.rev i)
  exact Fin.cast_injective _ (finFunctionFinEquiv.symm.injective h')

/-- The 17 bytes `msg` that `draw` hashes. -/
def pqvBytes (m : PqvMsg) : Bytes :=
  ⟨List.ofFn m.tag ++ List.ofFn (be32 m.index) ++ [m.level] ++ List.ofFn (be32 m.item) ++
    List.ofFn (be32 m.ctr), by simp⟩

theorem pqvBytes_injective : Function.Injective pqvBytes := by
  intro m m' h
  have h1 := congrArg Subtype.val h
  simp only [pqvBytes] at h1
  obtain ⟨h1, hD⟩ := List.append_inj h1 (by simp)
  obtain ⟨h1, hC⟩ := List.append_inj h1 (by simp)
  obtain ⟨h1, hl⟩ := List.append_inj h1 (by simp)
  obtain ⟨hA, hB⟩ := List.append_inj h1 (by simp)
  rw [List.ofFn_inj] at hA hB hC hD
  cases m
  cases m'
  simp only [List.cons.injEq, and_true] at hl
  simp only [PqvMsg.mk.injEq]
  exact ⟨hA, be32_injective hB, hl, be32_injective hC, be32_injective hD⟩

/-- The tag `"scal"` (ASCII). -/
def scalTag : Fin 4 → Byte := ![115, 99, 97, 108]

/-- The message of the scalar item `(j, c)` of the vault `index` at `level`:
    `"scal" | index | level | j | c`. -/
def scalMsg (index : Fin (2 ^ 32)) (level : Byte) (j c : ℕ) : PqvMsg :=
  ⟨scalTag, index, level, Fin.ofNat _ j, Fin.ofNat _ c⟩

/-- The tag `"perm"` (ASCII). -/
def permTag : Fin 4 → Byte := ![112, 101, 114, 109]

/-- The tag `"ckey"` (ASCII). -/
def ckeyTag : Fin 4 → Byte := ![99, 107, 101, 121]

/-- The messages of the KEY's other items: the permutation item `i`,
    `"perm" | index | level | i | 0` (line 224, hashed for `i = 78, ..., 1`), and the try `c` of
    the co-signature key, `"ckey" | index | level | 0 | c` (line 248). -/
def keyMsgI (index : Fin (2 ^ 32)) (level : Byte) : Fin 79 ⊕ Fin 66 → PqvMsg
  | .inl i => ⟨permTag, index, level, Fin.ofNat _ i, 0⟩
  | .inr c => ⟨ckeyTag, index, level, 0, Fin.ofNat _ c⟩

theorem keyMsgI_injective (index : Fin (2 ^ 32)) (level : Byte) :
    Function.Injective (keyMsgI index level) := by
  have hpc : permTag 0 ≠ ckeyTag 0 := by decide
  rintro (i | c) (i' | c') h
  · have h4 : (Fin.ofNat (2 ^ 32) i : Fin (2 ^ 32)) = Fin.ofNat _ i' := congrArg PqvMsg.item h
    have hv := congrArg Fin.val h4
    simp only [Fin.val_ofNat] at hv
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt (by norm_num)),
      Nat.mod_eq_of_lt (lt_of_lt_of_le i'.isLt (by norm_num))] at hv
    rw [Fin.ext hv]
  · exact absurd (congrFun (congrArg PqvMsg.tag h : permTag = ckeyTag) 0) hpc
  · exact absurd (congrFun (congrArg PqvMsg.tag h : ckeyTag = permTag) 0) (Ne.symm hpc)
  · have h5 : (Fin.ofNat (2 ^ 32) c : Fin (2 ^ 32)) = Fin.ofNat _ c' := congrArg PqvMsg.ctr h
    have hv := congrArg Fin.val h5
    simp only [Fin.val_ofNat] at hv
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le c.isLt (by norm_num)),
      Nat.mod_eq_of_lt (lt_of_lt_of_le c'.isLt (by norm_num))] at hv
    rw [Fin.ext hv]

/-- No message of the KEY's other items is a scalar message (the tags differ). -/
theorem keyMsgI_ne_scalMsg (index : Fin (2 ^ 32)) (level : Byte) (i : Fin 79 ⊕ Fin 66)
    (j c : ℕ) : keyMsgI index level i ≠ scalMsg index level j c := by
  have hp : permTag 0 ≠ scalTag 0 := by decide
  have hc : ckeyTag 0 ≠ scalTag 0 := by decide
  intro h
  rcases i with i | i
  · exact hp (congrFun (congrArg PqvMsg.tag h : permTag = scalTag) 0)
  · exact hc (congrFun (congrArg PqvMsg.tag h : ckeyTag = scalTag) 0)

section items
variable {I : Type} {E C : ℕ}

/-- The message of an item: `scalMsg` for the scalar items of the vault, `msgI` for the
    others. -/
def itemMsg (index : Fin (2 ^ 32)) (level : Byte) (msgI : I → PqvMsg) : Item I E C → PqvMsg
  | .inl i => msgI i
  | .inr p => scalMsg index level p.1 p.2

theorem itemMsg_injective {index : Fin (2 ^ 32)} {level : Byte} {msgI : I → PqvMsg}
    (hE : E ≤ 2 ^ 32) (hC : C + 1 ≤ 2 ^ 32) (hI : Function.Injective msgI)
    (hsep : ∀ i (j : Fin E) (c : Fin (C + 1)), msgI i ≠ scalMsg index level j c) :
    Function.Injective (itemMsg (E := E) (C := C) index level msgI) := by
  rintro (i | ⟨j, c⟩) (i' | ⟨j', c'⟩) h
  · exact congrArg Sum.inl (hI h)
  · exact absurd h (hsep i j' c')
  · exact absurd h.symm (hsep i' j c)
  · simp only [itemMsg, scalMsg, PqvMsg.mk.injEq, true_and] at h
    have hj := congrArg Fin.val h.1
    have hc := congrArg Fin.val h.2
    simp only [Fin.val_ofNat] at hj hc
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hE),
      Nat.mod_eq_of_lt (lt_of_lt_of_le j'.isLt hE)] at hj
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le c.isLt hC),
      Nat.mod_eq_of_lt (lt_of_lt_of_le c'.isLt hC)] at hc
    rw [Fin.ext hj, Fin.ext hc]

end items

end Introspection.PQSB
