/-
PinLevel88: the P2WSH lock with pins, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 88 of `qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit fe0ffbb, built by
`script_of(coms, pub, limits, k)` from the public test label 'p2wsh pins check'. Its
secrets follow from that label: a test lock, never to be funded.

1,985 bytes, 9 gates that ask [55, 59, 59, 59, 59, 59, 59, 59, 59] bytes, 79 commitments, pins at the first 4
positions, no clamp, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser of `PinsBytes.lean` on these bytes (`decide +kernel`, no axiom). `sound` is
`pin_bytes_chain` for them.
-/
import GateProof.PinsBytes

namespace Gate

namespace PinLevel88

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the bytes. -/
def lock : PinLock where
  pool := [
    h "5b58e3c347ffdbea9dd8ae8a7a9a10a02fa5a60b",
    h "0d69a284b798b937909cc9e82adb99ebed4576fb",
    h "2ea5c08df4c4e4825c221a57eac185e77210677f",
    h "22a8abab617effd4afe3ed636b68d6761b4aa149",
    h "596e775bb8405d9df2a054bdede65eb1fbc1e0f3",
    h "7530ff3b76c9e2b28383f66f978aa654eea0311d",
    h "4226c5a82ef590f9ea7c50386331e1edb4310fa6",
    h "ce68b3eb38b0baaec3f1d77dd5984adc16e19150",
    h "146e18fd573fa0bfcba53aa3323bfddf059ad41a",
    h "56e10b2dab3cd74b9a4b04af115a4c5272baba9d",
    h "60f0834db807eda04d671321d8025e6b5ee51221",
    h "e672847b28ca71ba1b2640706c57bed0e4d5948c",
    h "e828e83aa8f04c1421130db991863d214f7cf0c2",
    h "53956609d334e41aad6699f5acbedfd73fc8259a",
    h "562a8ad010d67625b7e2f05b42368b0996f26288",
    h "243de44972bf7016f44aada0e55e7e1790fe1b76",
    h "b0e8dcc4c22b7b8ab46f4441254a7b64235a1de8",
    h "05fc60d9552b6c1e9d48bae98b5dd0b97b0e79d5",
    h "79e74775fdb6328b66c4467532a1949f49d651a4",
    h "8c313decf16b273a4fb99358682e4334f9706661",
    h "c76556f119dd148c7e11be6375922f83fcf2d570",
    h "acf66ed0036bada005d7a339d14addb62c53c0f2",
    h "1df58b242735b8135790e49075243ff30e4d955d",
    h "83c932ae1bbe7725a07ac15c4ed8984652d3e3c1",
    h "b8334632fa5584feb7717807273436efb677a439",
    h "0c0b8ec7ba313b8f18157f8d327cc34ed7153de0",
    h "2a2a335a516f38ad9a737c598455e1c7c55054ac",
    h "ea0398cdf59d161de1e3af1361929a15e0db01f9",
    h "b2294485aeda4626a72527b2d6b4cf9a0caa7840",
    h "d009beb35546edadf35f911ad939c0a747817017",
    h "7cfe04ac15b691bfd81bcaa17e4c1333c986d7a3",
    h "13e967a60491862cc3bad273ddcc42420dbf81b4",
    h "371cc0f103af448f5436fc07fee3bb6b06a23130",
    h "b7a1439f76b800c6094044b36fb1adf20e1c56ed",
    h "eb0415e48a12813719efc9d50d35bf15e678d707",
    h "2768b3cfd3fba3df234e2b5a16cef89311bb2646",
    h "c876ef7c7fabd4d20e4b16af2eda4a27d6839e4b",
    h "bb6c3f9897c5239b694aea82d2c01c261260fab6",
    h "052be7e7f930ce75d3d27946c0803e6a4a55a8c6",
    h "fab86addd9ec97591fbff3c5f9547f8e4e00fd8b",
    h "231d33e92d17f04a6a27a6985e5700770ae17635",
    h "e9a37745723d1f1bd8db2c0b8711028aaf4b9401",
    h "6b3a1588f922104e8787cf6373800711954202b4",
    h "a686ab4792e0b873afc9446ef81242ec2ba71ec4",
    h "a0cdbba60a42c101a7299a4dd5f0c458dfe3e647",
    h "64e698ba2f82c4539f9d5956f944efe7e76ecafd",
    h "846b4ed2bc901d7361787dfd02157e8e047aa630",
    h "b22b8ffea84762e58933aacea26ebe4496b8b3e2",
    h "eed9d84b5a5b2e5b3967c11b2fe1528ac9679fa6",
    h "ddc4da4952997f728bb6efb67987392644aec68a",
    h "6fa23f3c70d0ea24ae5c3d32f1b010962628bc25",
    h "bc84ec0eddf133b21ea04d473457440b83a31bb1",
    h "5c3308ea3850ab688953b197eeb3213dcbe8dc73",
    h "9e9cf7a203a8dba30cb4b987fbd0d5e13cb43c87",
    h "a1447958fcd041561eb2bbe90ff46ed7f4801178",
    h "e8b8502362eac2146cfbeda59cae351b97d2b7e4",
    h "853d9470bbbe66a7cde12cec8ce7a1957349331e",
    h "c03a99f9a4842cafa9a5d8d8c323c35808ba6327",
    h "0c6f6a5b7d27ea8fcf76586355863a238362b42d",
    h "f0eab6543509a905a24b7b286a864dffb495a584",
    h "084f198c8368e19f7d62a3a4fc2b2d309ffc7acd",
    h "26972e6a5f77bf2b0f5f83edca929f2d097f40d2",
    h "932478246d26ed80aee5c40bb863a3460fb9e01c",
    h "1c3817f4eac12e1c6502f2039d4e096c26a9601d",
    h "5fb793646234593972df0688acf0243ee8cf52fc",
    h "940b73f29d9edbdc9b389bb3297713f0f497913b",
    h "6685772ea00f3b54b86b476ca7aeef5d073c950b",
    h "237de7c84f8408029644b7b5b6f7d12c66034486",
    h "998b7a3c1506ce6f234cf95980827e1461075d06",
    h "56a3680be0efd9f59e599053658fe9e81409a637",
    h "c14ea774603062f63eef9de463dbd4af8cc6af10",
    h "83510a8551e2566b12cd8432c20179589f063211",
    h "7adcd79a7ee500ebcd744c9d26fa97ad16822711",
    h "3f2fe94786405e7330bb2ab05be5719a789d21ec",
    h "81aaec7b8674ae60da731cf6145e32ecd3deb8fc",
    h "bbc90cb5f44a1c42e9e7cb45390309c09703bfed",
    h "9ea8e3ca2e5a829277b95a7418a904924c4f9a3f",
    h "d49e257a9a2c66bd4e48124e45216c92a69289bf",
    h "6ec9da541e2d3c2dd77c5e5c35f93792008fa0cc"]
  k := 4
  gates := [⟨false, 55⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "034a073bde3ac16d79697ab8ee838dc11cb872fbd14c7cef19b20f053d00792a30"

/-- The bytes of the script. -/
def script : Bytes := h "145b58e3c347ffdbea9dd8ae8a7a9a10a02fa5a60b140d69a284b798b937909cc9e82adb99ebed4576fb142ea5c08df4c4e4825c221a57eac185e77210677f1422a8abab617effd4afe3ed636b68d6761b4aa14914596e775bb8405d9df2a054bdede65eb1fbc1e0f3147530ff3b76c9e2b28383f66f978aa654eea0311d144226c5a82ef590f9ea7c50386331e1edb4310fa614ce68b3eb38b0baaec3f1d77dd5984adc16e1915014146e18fd573fa0bfcba53aa3323bfddf059ad41a1456e10b2dab3cd74b9a4b04af115a4c5272baba9d1460f0834db807eda04d671321d8025e6b5ee5122114e672847b28ca71ba1b2640706c57bed0e4d5948c14e828e83aa8f04c1421130db991863d214f7cf0c21453956609d334e41aad6699f5acbedfd73fc8259a14562a8ad010d67625b7e2f05b42368b0996f2628814243de44972bf7016f44aada0e55e7e1790fe1b7614b0e8dcc4c22b7b8ab46f4441254a7b64235a1de81405fc60d9552b6c1e9d48bae98b5dd0b97b0e79d51479e74775fdb6328b66c4467532a1949f49d651a4148c313decf16b273a4fb99358682e4334f970666114c76556f119dd148c7e11be6375922f83fcf2d57014acf66ed0036bada005d7a339d14addb62c53c0f2141df58b242735b8135790e49075243ff30e4d955d1483c932ae1bbe7725a07ac15c4ed8984652d3e3c114b8334632fa5584feb7717807273436efb677a439140c0b8ec7ba313b8f18157f8d327cc34ed7153de0142a2a335a516f38ad9a737c598455e1c7c55054ac14ea0398cdf59d161de1e3af1361929a15e0db01f914b2294485aeda4626a72527b2d6b4cf9a0caa784014d009beb35546edadf35f911ad939c0a747817017147cfe04ac15b691bfd81bcaa17e4c1333c986d7a31413e967a60491862cc3bad273ddcc42420dbf81b414371cc0f103af448f5436fc07fee3bb6b06a2313014b7a1439f76b800c6094044b36fb1adf20e1c56ed14eb0415e48a12813719efc9d50d35bf15e678d707142768b3cfd3fba3df234e2b5a16cef89311bb264614c876ef7c7fabd4d20e4b16af2eda4a27d6839e4b14bb6c3f9897c5239b694aea82d2c01c261260fab614052be7e7f930ce75d3d27946c0803e6a4a55a8c614fab86addd9ec97591fbff3c5f9547f8e4e00fd8b14231d33e92d17f04a6a27a6985e5700770ae1763514e9a37745723d1f1bd8db2c0b8711028aaf4b9401146b3a1588f922104e8787cf6373800711954202b414a686ab4792e0b873afc9446ef81242ec2ba71ec414a0cdbba60a42c101a7299a4dd5f0c458dfe3e6471464e698ba2f82c4539f9d5956f944efe7e76ecafd14846b4ed2bc901d7361787dfd02157e8e047aa63014b22b8ffea84762e58933aacea26ebe4496b8b3e214eed9d84b5a5b2e5b3967c11b2fe1528ac9679fa614ddc4da4952997f728bb6efb67987392644aec68a146fa23f3c70d0ea24ae5c3d32f1b010962628bc2514bc84ec0eddf133b21ea04d473457440b83a31bb1145c3308ea3850ab688953b197eeb3213dcbe8dc73149e9cf7a203a8dba30cb4b987fbd0d5e13cb43c8714a1447958fcd041561eb2bbe90ff46ed7f480117814e8b8502362eac2146cfbeda59cae351b97d2b7e414853d9470bbbe66a7cde12cec8ce7a1957349331e14c03a99f9a4842cafa9a5d8d8c323c35808ba6327140c6f6a5b7d27ea8fcf76586355863a238362b42d14f0eab6543509a905a24b7b286a864dffb495a58414084f198c8368e19f7d62a3a4fc2b2d309ffc7acd1426972e6a5f77bf2b0f5f83edca929f2d097f40d214932478246d26ed80aee5c40bb863a3460fb9e01c141c3817f4eac12e1c6502f2039d4e096c26a9601d145fb793646234593972df0688acf0243ee8cf52fc14940b73f29d9edbdc9b389bb3297713f0f497913b146685772ea00f3b54b86b476ca7aeef5d073c950b14237de7c84f8408029644b7b5b6f7d12c6603448614998b7a3c1506ce6f234cf95980827e1461075d061456a3680be0efd9f59e599053658fe9e81409a63714c14ea774603062f63eef9de463dbd4af8cc6af101483510a8551e2566b12cd8432c20179589f063211147adcd79a7ee500ebcd744c9d26fa97ad16822711143f2fe94786405e7330bb2ab05be5719a789d21ec1481aaec7b8674ae60da731cf6145e32ecd3deb8fc14bbc90cb5f44a1c42e9e7cb45390309c09703bfed149ea8e3ca2e5a829277b95a7418a904924c4f9a3f14d49e257a9a2c66bd4e48124e45216c92a69289bf146ec9da541e2d3c2dd77c5e5c35f93792008fa0cc014f797a015179a988014e7a7a01527aa6880151797a015379a98801507a51937a01547aa6880153797a015579a98801527a52937a01567aa6880155797a015779a98801547a53937a01587aa68801577a7a015879a988015a7a7a015b79a988015d7a7a015e79a98801607a7a016179a98801637a7a016479a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201378878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21034a073bde3ac16d79697ab8ee838dc11cb872fbd14c7cef19b20f053d00792a30ac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : pparse script = some (lock.prefixOps.map POp.norm, lock.rest.norm) := by
  decide +kernel

theorem valid : lock.Valid := by unfold PinLock.Valid; decide +kernel

/-- Every commitment has 20 bytes: contract 4 makes it no number and contract 5 no key. -/
theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.k = 4 ∧ lock.gates.length = 9 ∧ lock.pool.length = 79 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contracts 4 and 5, every function `rip` for `OP_RIPEMD160`, and the first three contracts as
every statement about a script: for each position an index, the gate's items and, at the first 4,
a tag, and a last item; the indexes run `pinRun` on the 79 commitments in the order of the
stack, each position taking the hash of its opening and each pinned one the `rip` of its tag; these
13 entries with some rest are a rearrangement of the pool; every gate's four checks hold and
`T` has exactly the gate's length; the last item verifies under the key; the 10 script codes
are pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {n : ℕ} [Fact n.Prime] {Ty : Type} (E : Env n Ty) (rip : Bytes → Bytes)
    (hnumb : NumberBytes E) (hlong : LongNumberContract E) (hkey : KeyLengthContract E)
    (w : List Bytes) (hacc : PinBytesAccept E rip script w) :
    ∃ idx tags ds rs last left sepEnd, w = pflat lock.k 0 idx tags rs ++ [last] ∧
      idx.length = lock.gates.length ∧ tags.length = lock.k ∧
      List.Forall₂ (fun x d => E.numOf x = some d) idx ds ∧
      pinRun lock.k 0 lock.pool.reverse ds =
        some (rs.map fun r => E.hash160 r.H, tags.map rip, left) ∧
      ((rs.map fun r => E.hash160 r.H) ++ tags.map rip ++ left).Perm lock.pool ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  pin_bytes_chain E rip hnumb hlong hkey lock script parse_eq valid len20 chain w hacc

end PinLevel88

end Gate
