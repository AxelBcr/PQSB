/-
PinLevel80: the P2WSH lock with pins, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 80 of `qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit fe0ffbb, built by
`script_of(coms, pub, limits, k)` from the public test label 'p2wsh pins check'. Its
secrets follow from that label: a test lock, never to be funded.

1,985 bytes, 9 gates that ask [56, 59, 59, 59, 59, 59, 59, 59, 59] bytes, 79 commitments, pins at the first 4
positions, no clamp, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser of `PinsBytes.lean` on these bytes (`decide +kernel`, no axiom). `sound` is
`pin_bytes_chain` for them.
-/
import GateProof.PinsBytes

namespace Gate

namespace PinLevel80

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
    h "5804bf0de46a8366ad1931035be6afa210477be6",
    h "98abd190ee9096cb02db686c072751e3d0340aa2",
    h "19c40940543b2aa09ea3f9af1582c040ef6d06a5",
    h "ae03f0590879cc3e9ec152f567b0b1130e66c88c",
    h "c1629a780bd8bd0656a54524fbaf68ac505f7a0b",
    h "0650298aab5bc3323c2677cfc034ad28ba550977",
    h "204d131b36aa6458bfbbf560204af14d875172f1",
    h "1227caffa8ca21708771c268b72cc9b825e7e8bf",
    h "f584648f2e860ecd80e302ce02d4b7d96955af00",
    h "c0bbe68b41cdbbd16e39dc5bcb25d70e65041902",
    h "35d62773684532518aaa62f5c137769a753eb1da",
    h "1b562503ffd2db539e0f7d6039d4c17d90b7c89b",
    h "593243c150818dc9c732594160e489966fcdf9aa",
    h "5ec76127b3b4b139287acf17e3a8cadfdd409dfa",
    h "9c385004624b0cf3a11d239dabb662c32d72ca5c",
    h "1618bd42912c77ab57c03b18bb3921cdef3739c0",
    h "1a21e237e4c1ea0a2469d12ceb9253b07f24e0ba",
    h "e04dd5dc7d5f5d7920a82fc6b33d31a013370b81",
    h "b72ea778fb928426b9d5b0a70e9448d484b2ee08",
    h "79c3f83a818c61d2d9eb5b1131c038e3fe420fb9",
    h "0bf733239c1997a063cdfeec1a52b6c616f75ba4",
    h "452cc5dd768baa1a47ccc57cf253cc327a7adb01",
    h "8a83041c3e65683536f370baed1baf6842e6f5a1",
    h "ee87c3f7a774fc67e25866f08c4e251e41dfa74b",
    h "d13e99b8e2140e84e80c0bcff726b9aa5dd2d24c",
    h "4b5204201180312a1cfe14c73a3c7d90d0f74a8b",
    h "a724cdc4eebfe5920b911c53ad4ab564305d8228",
    h "7a7d2fc9eaf19bbfdda5ed8720da31c06dcc981e",
    h "5b12d6198ceb52cda1f82f4c75e2d931a02ce6d5",
    h "0d05156169bdf9a544a597b7024282fc4f359116",
    h "d5d975beafe2dd88d244c2e748a34fee2807fb27",
    h "e39a64238e2f267e9f8c0009edb5a591d816bf5d",
    h "4907c0abf4cbda0734c32e0aafe1b149068af713",
    h "34ed286c3cd4bc8c9bdab82a79c6770fce238097",
    h "9ad259fd68065ed5ab605aebfc69705b5c07830b",
    h "5ba1c71be1eb51b8be5d1e7c369bfcde43176402",
    h "2b98a1de2c12a036ea8a76a5081499224ac05e7c",
    h "1b1954968240cb8ac9bc5c622a5711a0269bea53",
    h "14a4d97840f19f51e5d0acfb50c760c51ea066b2",
    h "d53a3115c319b43f80fe559bbf7d2465b6c545a3",
    h "3f01335676e8f67537a260a684ab0c7bdd7c02d6",
    h "eacfaed6371795d44360b4302c9129b5dc5e5230",
    h "0a95b349f0b80c8f119149c6447484f20fdaf2ed",
    h "0e707b479379c3a16f09037767b263aa1113d966",
    h "b37a74244c935877e461e621855a845f3085ec48",
    h "465aaf694228be0083a0941e444a41b32a5af989",
    h "60bac983fd2c2e98d5e754e2ae425202dba65b5d",
    h "75f7bdecb569b753d4754f936c4bcb360d750fa6",
    h "06c31437862a301528eef8ea783ac8db2f391dc7",
    h "c8bd9e00f42afc649a08dd91a9ec6a5a6b6c3695",
    h "ae0a15c645205f87c4044215d04446805427e9d7",
    h "79c8814211c0caa1bf5e33e98e0c1bd7d82586db",
    h "0025789849a8ccb10a2923ea6ac47a4884fd718d",
    h "81067ac471db6785ded4ebd946f80e25a3772189",
    h "51e5f717b3886a66570ff9c69dd56911324b8b17",
    h "d85fdf100a40999c2148a26c963ebe7658ebaafa",
    h "a6c0e9606e01cd4986edbc9d36d6ae8fcb6ffc82",
    h "ae8e6e661557bd6c668e726fa886af1c20c639d9",
    h "cc0c2674bfa88cfc53b5a387e53a4599af61d659",
    h "91ec2fa59f520fabac09ca8a81882a56e3c5e3b0",
    h "4f72c5d1c639246fa6b939e8144f3f5dca2a9be2",
    h "61954234ac95da77357d49c59ca53cd29f049b7b",
    h "1f939caeb47ba2f668889cf13cb4a75a1f5c15b4",
    h "e8f30324d3189738b276e7c30150b6f0d3497e66",
    h "003e1da84de7b1fd196f910e2648dfe0fb842081",
    h "10ccb35c9dded0350a9372700e8a3c338e4ad4f4",
    h "0064e134405e8407749098312613183320055b6a",
    h "fb9d7c97b48ab0d72c06b5a55422ef3ff155f000",
    h "87b90148b511461c724fe2c649633c2ea70402ea",
    h "c394d00cbf0219af959e2927b1cac246a1707b40",
    h "060b4e1b27e33a4078b289c47bd5af7f93d9523f",
    h "396dce185490cabb2237305930895c599a3b0e79",
    h "ea256819de559dd67875b899f67f606de041ef17",
    h "75d5018c7f7e5a0a31e7130ec7cef47b80f88e7d",
    h "d39ce138e2e9c9f09adbaea56094d9c7afed6a8d",
    h "10f13155b7cc6bbab392fd382b302b34865c230d",
    h "30b9f9b963845c8e4f4e9538b4dcadc93ac19166",
    h "55de09ef5a696eda84a6bf680e2fedc27ff93479",
    h "64c8b730d0cc8419e1f3993ace395eca6b578e00"]
  k := 4
  gates := [⟨false, 56⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "03275ada91b471d5acfa98613767ec4a8b91f167edb3fc48dd5ca28de207f54815"

/-- The bytes of the script. -/
def script : Bytes := h "145804bf0de46a8366ad1931035be6afa210477be61498abd190ee9096cb02db686c072751e3d0340aa21419c40940543b2aa09ea3f9af1582c040ef6d06a514ae03f0590879cc3e9ec152f567b0b1130e66c88c14c1629a780bd8bd0656a54524fbaf68ac505f7a0b140650298aab5bc3323c2677cfc034ad28ba55097714204d131b36aa6458bfbbf560204af14d875172f1141227caffa8ca21708771c268b72cc9b825e7e8bf14f584648f2e860ecd80e302ce02d4b7d96955af0014c0bbe68b41cdbbd16e39dc5bcb25d70e650419021435d62773684532518aaa62f5c137769a753eb1da141b562503ffd2db539e0f7d6039d4c17d90b7c89b14593243c150818dc9c732594160e489966fcdf9aa145ec76127b3b4b139287acf17e3a8cadfdd409dfa149c385004624b0cf3a11d239dabb662c32d72ca5c141618bd42912c77ab57c03b18bb3921cdef3739c0141a21e237e4c1ea0a2469d12ceb9253b07f24e0ba14e04dd5dc7d5f5d7920a82fc6b33d31a013370b8114b72ea778fb928426b9d5b0a70e9448d484b2ee081479c3f83a818c61d2d9eb5b1131c038e3fe420fb9140bf733239c1997a063cdfeec1a52b6c616f75ba414452cc5dd768baa1a47ccc57cf253cc327a7adb01148a83041c3e65683536f370baed1baf6842e6f5a114ee87c3f7a774fc67e25866f08c4e251e41dfa74b14d13e99b8e2140e84e80c0bcff726b9aa5dd2d24c144b5204201180312a1cfe14c73a3c7d90d0f74a8b14a724cdc4eebfe5920b911c53ad4ab564305d8228147a7d2fc9eaf19bbfdda5ed8720da31c06dcc981e145b12d6198ceb52cda1f82f4c75e2d931a02ce6d5140d05156169bdf9a544a597b7024282fc4f35911614d5d975beafe2dd88d244c2e748a34fee2807fb2714e39a64238e2f267e9f8c0009edb5a591d816bf5d144907c0abf4cbda0734c32e0aafe1b149068af7131434ed286c3cd4bc8c9bdab82a79c6770fce238097149ad259fd68065ed5ab605aebfc69705b5c07830b145ba1c71be1eb51b8be5d1e7c369bfcde43176402142b98a1de2c12a036ea8a76a5081499224ac05e7c141b1954968240cb8ac9bc5c622a5711a0269bea531414a4d97840f19f51e5d0acfb50c760c51ea066b214d53a3115c319b43f80fe559bbf7d2465b6c545a3143f01335676e8f67537a260a684ab0c7bdd7c02d614eacfaed6371795d44360b4302c9129b5dc5e5230140a95b349f0b80c8f119149c6447484f20fdaf2ed140e707b479379c3a16f09037767b263aa1113d96614b37a74244c935877e461e621855a845f3085ec4814465aaf694228be0083a0941e444a41b32a5af9891460bac983fd2c2e98d5e754e2ae425202dba65b5d1475f7bdecb569b753d4754f936c4bcb360d750fa61406c31437862a301528eef8ea783ac8db2f391dc714c8bd9e00f42afc649a08dd91a9ec6a5a6b6c369514ae0a15c645205f87c4044215d04446805427e9d71479c8814211c0caa1bf5e33e98e0c1bd7d82586db140025789849a8ccb10a2923ea6ac47a4884fd718d1481067ac471db6785ded4ebd946f80e25a37721891451e5f717b3886a66570ff9c69dd56911324b8b1714d85fdf100a40999c2148a26c963ebe7658ebaafa14a6c0e9606e01cd4986edbc9d36d6ae8fcb6ffc8214ae8e6e661557bd6c668e726fa886af1c20c639d914cc0c2674bfa88cfc53b5a387e53a4599af61d6591491ec2fa59f520fabac09ca8a81882a56e3c5e3b0144f72c5d1c639246fa6b939e8144f3f5dca2a9be21461954234ac95da77357d49c59ca53cd29f049b7b141f939caeb47ba2f668889cf13cb4a75a1f5c15b414e8f30324d3189738b276e7c30150b6f0d3497e6614003e1da84de7b1fd196f910e2648dfe0fb8420811410ccb35c9dded0350a9372700e8a3c338e4ad4f4140064e134405e8407749098312613183320055b6a14fb9d7c97b48ab0d72c06b5a55422ef3ff155f0001487b90148b511461c724fe2c649633c2ea70402ea14c394d00cbf0219af959e2927b1cac246a1707b4014060b4e1b27e33a4078b289c47bd5af7f93d9523f14396dce185490cabb2237305930895c599a3b0e7914ea256819de559dd67875b899f67f606de041ef171475d5018c7f7e5a0a31e7130ec7cef47b80f88e7d14d39ce138e2e9c9f09adbaea56094d9c7afed6a8d1410f13155b7cc6bbab392fd382b302b34865c230d1430b9f9b963845c8e4f4e9538b4dcadc93ac191661455de09ef5a696eda84a6bf680e2fedc27ff934791464c8b730d0cc8419e1f3993ace395eca6b578e00014f797a015179a988014e7a7a01527aa6880151797a015379a98801507a51937a01547aa6880153797a015579a98801527a52937a01567aa6880155797a015779a98801547a53937a01587aa68801577a7a015879a988015a7a7a015b79a988015d7a7a015e79a98801607a7a016179a98801637a7a016479a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201388878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2103275ada91b471d5acfa98613767ec4a8b91f167edb3fc48dd5ca28de207f54815ac"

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

end PinLevel80

end Gate
