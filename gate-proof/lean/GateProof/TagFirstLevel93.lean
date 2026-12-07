/-
TagFirstLevel93: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 93 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 2 arrangements.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,036 bytes, schedule `AllBlClllllf` with joins `424`, 9 positions that ask [55, 59, 59, 59, 59, 59, 59, 59, 59] bytes,
82 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstLevel93

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the builder. -/
def lock : TLock where
  pool := [
    h "4546e0dbf1c5c3df2f623cc91a9b5433de3e43ff",
    h "52e0f51bc082652152e3a648c70875b51ad9d4c4",
    h "9bf74b7378f6502d79bf9b061ad397f875353847",
    h "34f9b506ff3b3104dddda583d883662c7476242c",
    h "5cbd699d2a85f8c1fbb5700f13dd210092b2b3ea",
    h "018b9fb0fe1eee60461e1958f1871617de6d6f08",
    h "1d488a8affceb66feef9128c29276fee2571208b",
    h "b54dcb4995908ec83343ba553034ad8fc0194f01",
    h "817bca2292c5541d86bd72435b0c981e22289b2c",
    h "c45d698ba873a37ab0c74b957f0bf044916ca72c",
    h "11864b6a637925ff892b92ec85a1847288e60283",
    h "bc659869e12f7a962ea9f2ce9f892f0d06283d11",
    h "86238b7a7f7439a2da11def9d74eae244559841f",
    h "fd59bf507bf7a6198d80ce3b0bc553a245a6ffbc",
    h "1556c999daf2c428a37952ce1f774577c013d114",
    h "17a8d161efb1fd32f8b1df0ebeefe068a564786f",
    h "fb1b92849ff1a0502a90e6ea04563427ea925bd9",
    h "6d0009c7413fed8a43a1aecbd565fda86f5183a9",
    h "4b25594b11b57b9b4affb470f518248642203e75",
    h "389c6fa264d4997bee88d8e0ac15326f5ed083e5",
    h "1fcf036186b52506dd173a59c344726930cf625a",
    h "6bc9b216404e66c50252481091a0120c8700323c",
    h "bad7321015a65375632dda5d697d3eaefb610b00",
    h "62e1ebdbbdd971414f715d152d5e32db8f25fe1d",
    h "0fbfbfa4401b7033eb27817aae2fd5522f52729a",
    h "3504eb0110d5676ba4b591428097970893d16b7d",
    h "1eba794c989f743ef9bebc3ea359947474992774",
    h "5e268c83464168c2cc340d9554e380ff788bb316",
    h "c598838b824ebfd104f1b54c5c75db17660c1e20",
    h "c0eea23d1e8f5826943a235f78262d33c8056ef8",
    h "e1741e78a36885312c8c450407ac1461a11e2400",
    h "7cbbb7de5958aea406b901b0d06005df8283262f",
    h "2b700a046030c8271b83b1a8b6ca22d28117aa54",
    h "7baf34e8562bde32677f19739b383e58784d69ab",
    h "ec4fd2702352e4d37622c135861ab0aeee18e0f5",
    h "5f4ad7c29b9a49c18abdfe8fdec4f6da5d037209",
    h "8fc9fc9fd4af744cb8e8a7794ab195a603076994",
    h "bc02db4eb30f856ae53b7e893226930134f0fd4f",
    h "c62e48e28faa150c9b90f754ce0468df2a290989",
    h "2b8539819da19040a79f1c4d845f16e993cd494e",
    h "d1ef892216271b0cab83dafb59203f5f73af1577",
    h "f9b0939af101222440f01e437fc6bfa514309821",
    h "053baa5f706eb6758fe77978061462defba49692",
    h "862fd9ca8618817e8bed0519b3ba10f7afd4042d",
    h "52a921302d72877128ac6e20c556903dad031495",
    h "b6c4449155677e074b265a31754c5c0ab05aaf87",
    h "ea65d1518f5a318ff4f7cb0d10c9fcae84fe632e",
    h "44778b7976e617cc290817b13619321f82d79c6b",
    h "dc16643a77d00707c76ccdb0213d6c1a98402f9c",
    h "384f76d3cc6e93c9f4d00e91fb9d7143572b0e0d",
    h "72b06234560f5ffd78b7882af4fb61cf51c513e3",
    h "8efbb76afe70536e377f418c2b4a082191f6775b",
    h "a879c203512f0893d4c0aabcecea121d564d4e26",
    h "117259047949155ad21829d1405e09064164c6ee",
    h "1d4b640cbc86a556c6a7db74add3bde56b31cd6f",
    h "8e8ebc7ff7f1a3ab08c897abff2b27168d24d3b9",
    h "3ec8eed1babb5cd0a511ef4dcfecdebe17cc668a",
    h "ed0091b120a82b84305b27572353110d85bfd2fd",
    h "81a2bfa7678750b7f00489e7376b5f47c95dd02e",
    h "ed10faf807a164ace89904b7d42b9a3c816b6328",
    h "41dfc93ce0a15715615d3df896bdfb68ddd1bf37",
    h "08f4f7c2c6f521fae9aa74cdd7fcb3a43e8b58ac",
    h "ed38439f79bbbad766e53c45b09b8b6031256550",
    h "bc9403f223a144c128dfe04d0cb88050672c5ad7",
    h "2a44a195724ccc86b28efd8144de4c0e0137632c",
    h "9c27a56c926ad8863bab5bfff6abdce016b9592a",
    h "96e3444ad1ec5a1576d5ef0bcae6f67e92ad9128",
    h "592dbbac075f1f41297382e26addbf53ba0871dd",
    h "e920bb6e52b5728fc6258cc8a7669b222a5638c4",
    h "8237f2f97acb9aafb182a4187ba2fbde822399d6",
    h "47c2b6e4823858350cd695a49dbfd8df6d23b99c",
    h "99f267cb5cda4d07f81975ca16799d4bb5500bff",
    h "8e13cb36754a2ccddb31a83d647721b42485b847",
    h "5b4b399fe8fed68df65d1a55ab8f3d3713d6dad0",
    h "82b666ddf23b8d9195c732da87db46fb6c1102a8",
    h "f7fc90ac1a4e829faa4f0e63c46b6503f10d30f9",
    h "9691b6fd5b5ee1d6efc8f1fa2a97f80f1c68d447",
    h "1e28b7210eb20ac08d449371ca17e7d3a8481b77",
    h "3e8ac18a3ba8c9b714d70752ec6843707affe4cd",
    h "58b9e1becea00782f3aedb622ccaac052624ef2b",
    h "5df3047aa27ed80265a3a5b29f5aadbc9d3b555e",
    h "615263d46d0df89c3f6b4ecd191a9de5254d338a"]
  ngroups := 3
  evs := [.grp 0 4 [7, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [6, 2], .look 1 1 2, .grp 2 4 [5, 4, 3], .look 2 2 3, .look 2 1 4, .look 2 0 5, .look 1 0 6, .look 0 0 7, .free 8]
  gates := [⟨false, 55⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "02c94480f95720e46ab3bcd1e8b6c36ae5ce508b1eefdca084e98d3331fc0bcbd2"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "144546e0dbf1c5c3df2f623cc91a9b5433de3e43ff1452e0f51bc082652152e3a648c70875b51ad9d4c4149bf74b7378f6502d79bf9b061ad397f8753538471434f9b506ff3b3104dddda583d883662c7476242c145cbd699d2a85f8c1fbb5700f13dd210092b2b3ea14018b9fb0fe1eee60461e1958f1871617de6d6f08141d488a8affceb66feef9128c29276fee2571208b14b54dcb4995908ec83343ba553034ad8fc0194f0114817bca2292c5541d86bd72435b0c981e22289b2c14c45d698ba873a37ab0c74b957f0bf044916ca72c1411864b6a637925ff892b92ec85a1847288e6028314bc659869e12f7a962ea9f2ce9f892f0d06283d111486238b7a7f7439a2da11def9d74eae244559841f14fd59bf507bf7a6198d80ce3b0bc553a245a6ffbc141556c999daf2c428a37952ce1f774577c013d1141417a8d161efb1fd32f8b1df0ebeefe068a564786f14fb1b92849ff1a0502a90e6ea04563427ea925bd9146d0009c7413fed8a43a1aecbd565fda86f5183a9144b25594b11b57b9b4affb470f518248642203e7514389c6fa264d4997bee88d8e0ac15326f5ed083e5141fcf036186b52506dd173a59c344726930cf625a146bc9b216404e66c50252481091a0120c8700323c14bad7321015a65375632dda5d697d3eaefb610b001462e1ebdbbdd971414f715d152d5e32db8f25fe1d140fbfbfa4401b7033eb27817aae2fd5522f52729a143504eb0110d5676ba4b591428097970893d16b7d141eba794c989f743ef9bebc3ea359947474992774145e268c83464168c2cc340d9554e380ff788bb31614c598838b824ebfd104f1b54c5c75db17660c1e2014c0eea23d1e8f5826943a235f78262d33c8056ef814e1741e78a36885312c8c450407ac1461a11e2400147cbbb7de5958aea406b901b0d06005df8283262f142b700a046030c8271b83b1a8b6ca22d28117aa54147baf34e8562bde32677f19739b383e58784d69ab14ec4fd2702352e4d37622c135861ab0aeee18e0f5145f4ad7c29b9a49c18abdfe8fdec4f6da5d037209148fc9fc9fd4af744cb8e8a7794ab195a60307699414bc02db4eb30f856ae53b7e893226930134f0fd4f14c62e48e28faa150c9b90f754ce0468df2a290989142b8539819da19040a79f1c4d845f16e993cd494e14d1ef892216271b0cab83dafb59203f5f73af157714f9b0939af101222440f01e437fc6bfa51430982114053baa5f706eb6758fe77978061462defba4969214862fd9ca8618817e8bed0519b3ba10f7afd4042d1452a921302d72877128ac6e20c556903dad03149514b6c4449155677e074b265a31754c5c0ab05aaf8714ea65d1518f5a318ff4f7cb0d10c9fcae84fe632e1444778b7976e617cc290817b13619321f82d79c6b14dc16643a77d00707c76ccdb0213d6c1a98402f9c14384f76d3cc6e93c9f4d00e91fb9d7143572b0e0d1472b06234560f5ffd78b7882af4fb61cf51c513e3148efbb76afe70536e377f418c2b4a082191f6775b14a879c203512f0893d4c0aabcecea121d564d4e2614117259047949155ad21829d1405e09064164c6ee141d4b640cbc86a556c6a7db74add3bde56b31cd6f148e8ebc7ff7f1a3ab08c897abff2b27168d24d3b9143ec8eed1babb5cd0a511ef4dcfecdebe17cc668a14ed0091b120a82b84305b27572353110d85bfd2fd1481a2bfa7678750b7f00489e7376b5f47c95dd02e14ed10faf807a164ace89904b7d42b9a3c816b63281441dfc93ce0a15715615d3df896bdfb68ddd1bf371408f4f7c2c6f521fae9aa74cdd7fcb3a43e8b58ac14ed38439f79bbbad766e53c45b09b8b603125655014bc9403f223a144c128dfe04d0cb88050672c5ad7142a44a195724ccc86b28efd8144de4c0e0137632c149c27a56c926ad8863bab5bfff6abdce016b9592a1496e3444ad1ec5a1576d5ef0bcae6f67e92ad912814592dbbac075f1f41297382e26addbf53ba0871dd14e920bb6e52b5728fc6258cc8a7669b222a5638c4148237f2f97acb9aafb182a4187ba2fbde822399d61447c2b6e4823858350cd695a49dbfd8df6d23b99c1499f267cb5cda4d07f81975ca16799d4bb5500bff148e13cb36754a2ccddb31a83d647721b42485b847145b4b399fe8fed68df65d1a55ab8f3d3713d6dad01482b666ddf23b8d9195c732da87db46fb6c1102a814f7fc90ac1a4e829faa4f0e63c46b6503f10d30f9149691b6fd5b5ee1d6efc8f1fa2a97f80f1c68d447141e28b7210eb20ac08d449371ca17e7d3a8481b77143e8ac18a3ba8c9b714d70752ec6843707affe4cd1458b9e1becea00782f3aedb622ccaac052624ef2b145df3047aa27ed80265a3a5b29f5aadbc9d3b555e14615263d46d0df89c3f6b4ecd191a9de5254d338a01757a01587a01547a6f94947a0281007aa6887a015479a9887a015679a988016c7a01597a6e94907a017b7aa6887a015979a98801657a01617a015d7a6f94947a01777aa6887a015d79a9887a015f79a9887a016179a9887a016379a9887a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201378878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2102c94480f95720e46ab3bcd1e8b6c36ae5ce508b1eefdca084e98d3331fc0bcbd2ac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : tparse script = some (lock.prefixOps.map IOp.norm, lock.rest.norm) := by
  decide +kernel

/-- What `tlock_sound` asks of the schedule. -/
theorem ok : lock.ok = true := by decide +kernel

/-- Every position is looked up once and every group checked once, as `tag_party` asks. -/
theorem cover : lock.cover = true := by decide +kernel

theorem nodup : lock.pool.Nodup := by decide +kernel

theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.gates.length = 9 ∧ lock.pool.length = 82 ∧ lock.ngroups = 3 ∧
    lock.evs.length = 12 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion and
contracts 5, 7 and 8, and every function `rip` for `OP_RIPEMD160`: the witness by name and one last
item; the walk of `ilock.run` takes every event, each position's opening and each group's tag giving
a different entry of the 82 commitments; every join holds; every gate's four checks hold and
`T` has exactly the gate's length; the last item verifies under the key; the 10 script codes are
pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {n : ℕ} [Fact n.Prime] {Ty : Type} (E : Env n Ty) (A : IArith) (rip : Bytes → Bytes)
    (hnumb : NumberBytes E) (hA : IntContract E A) (hD : DigestLengthContract E rip)
    (hkey : KeyLengthContract E) (w : List Bytes) (hacc : TagBytesAccept E A rip script w) :
    ∃ (v : TLabel → Bytes) (last : Bytes) (S : TW) (rs : List PRead) (sepEnd : ℕ),
      w = (below0 lock.ngroups lock.gates.length).reverse.map v ++ [last] ∧
      twalkRun (fun p => E.hash160 (v (.gH p))) (fun g => rip (v (.tag g))) lock.G0
        ⟨lock.pool.reverse, fun _ => 0, [], []⟩ lock.evs = some S ∧
      twalkJoins S = true ∧
      flat rs = (belowEnd lock.gates.length).reverse.map v ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  tag_bytes_chain E A rip hnumb hA hD hkey lock script parse_eq ok len20 nodup chain w hacc

end TagFirstLevel93

end Gate
