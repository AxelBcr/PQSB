import VCVio.OracleComp.Constructions.SampleableType.Measure
import Mathlib.Data.Set.Finite.List

/-! The PQSB instance of the hash chains: the types.

    The links of a PQSB chain are Script hash opcodes applied to stack
    elements. A stack element is a byte string of at most 520 bytes
    (`script.MAX_PUSH`). The random oracle `H : Point → Answer` takes a string
    tagged with the name of a hash function to a 256-bit answer; points with
    different tags have independent answers, so the tags give independent
    oracles for SHA256, RIPEMD160 and SHA1. A link reads the answer as the
    digest of its function (`Layout.lean`). -/
namespace Introspection.PQSB

/-- A byte. -/
abbrev Byte := Fin 256

/-- The byte strings of at most 520 bytes, the Script stack element limit. -/
abbrev Bytes := {l : List Byte // l.length ≤ 520}

noncomputable instance : Fintype Bytes := (List.finite_length_le Byte 520).fintype

/-- A list cut to its first 520 bytes. Every string the builders hash is shorter. -/
def Bytes.ofList (l : List Byte) : Bytes := ⟨l.take 520, List.length_take_le 520 l⟩

/-- The hash functions of the links. -/
inductive Tag
  | sha256
  | ripemd160
  | sha1
  deriving DecidableEq

instance : Fintype Tag :=
  ⟨{.sha256, .ripemd160, .sha1}, fun t => by cases t <;> simp⟩

/-- A point of the oracle: a byte string tagged with a hash function. -/
abbrev Point := Tag × Bytes

/-- An answer of the oracle: 32 bytes. -/
abbrev Answer := Fin 32 → Byte

theorem card_answer : Fintype.card Answer = 2 ^ 256 := by
  simp

end Introspection.PQSB
