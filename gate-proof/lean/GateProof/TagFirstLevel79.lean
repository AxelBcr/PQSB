/-
TagFirstLevel79: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 79 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 1 arrangement.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,686 bytes, schedule `AllBlCllllf` with joins `422`, 8 positions that ask [56, 59, 59, 59, 59, 59, 59, 59] bytes,
113 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstLevel79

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
    h "e9a599d8ad5241920ee38346a8745d5502a96162",
    h "c58ce13a201041105fe6b75d82fd54b1e5072fdf",
    h "fb4ca1d1d15749306ed4edc7823d453787f10071",
    h "17af25749c83b504a276030135bf3ba08c33d7c6",
    h "0ac6741279b205f52101b30355b41d69a2079ac2",
    h "158c58d7933c13a22ec669136780cb36c223fdca",
    h "70e0ebd1be6ff9d16aba4ea6271d5323835c2a93",
    h "3313a7f822f52126c5d2a03774afb92bef9d09a7",
    h "b77fc910ce6029e5a1f8c6a50a8f8bf6eb9d45e4",
    h "8387b3c4f9e9bb612a6cdd368ee669ec6b674f30",
    h "731f0742a55ed9106a625422c32565c3418d4a95",
    h "84c8b424a17ff49fad99d1e5a620f388c49da450",
    h "4bc3bde306082eaca3264924ba7f9899aefec061",
    h "314e580cb9f033af0872695c11541348b2ca564a",
    h "772676a4a94a384a61600ac3e897a69bf7037b72",
    h "583ff7f700848626019c4438ceefca525b5d99cf",
    h "849ccd5e23aa83b600f0ae59654508715813bc19",
    h "b1da3e7a045c2ac96cd3544a7c4b79d8e9db2d1d",
    h "e8c947f681041804b3c262a21f7d3e28ac668266",
    h "149a9a896a48e7ed46220b9356cfd39cb7b5ec31",
    h "6c10f9d3a7197fd81783f2707d539b19a7b49a6c",
    h "0ce75baad1e74b74ba6f24ec954686d0138a254b",
    h "a0e436611969165fd7b3e0808ade5dea8786814d",
    h "406bacd5b330cd36a416a0a9d7ff5608dc679c78",
    h "dba9b08d97ead6f6083fea6cefe31203d5b03602",
    h "a45223b9a3bc7c3eb44d7046bd34430662f04361",
    h "3ddc9ecabd305ab602da9351e9f023a75f02fc61",
    h "aee782ec98f42cdfe6c4e860b4604f59100890b8",
    h "f2dc115692d631fb8543c8d7a4e67b62424a31a2",
    h "8a3c663ac121102d03af26839af1c5e30d99f777",
    h "44a474d6e7a863ae4205cd850d003ca976ea2661",
    h "5746701881b68717c34f76aa17699e33ff41d845",
    h "5e0cb44fc23443fba9fa43f5d796a01d6e59936d",
    h "9fa18acfc75499f4be9747c3506a312f7f6262ba",
    h "7efdfd9613156dacce7c04e86080442e86019452",
    h "92b94e995a6e234781daf93fa49e5d0751e8cce7",
    h "396c6f3b574168388a27a6be6b644e33595cb7f7",
    h "cb29f94baa50ccef4900f804cc524065da456827",
    h "aa6f471b6fea5696092544baaf24f2c7734422df",
    h "96dfcf262ee037b8772178cbcc19ea5442afb5c5",
    h "cca27978f5bd6acba3e8fafa14c3ec14336d74e3",
    h "035e5e040419dd5bb0df604186cffafb353155a1",
    h "7685b290139e08fa1a9b098924bce20188c826b9",
    h "c6396c8c720c4ef2f983b8ecbf859c179615be81",
    h "b3eecc3d9894242327de083fc7962dc45a808bb2",
    h "6e96f1270fcd7fa855dfc0e99757445151d034ca",
    h "705865b6632ebf48f627ac45a8df575146ca8456",
    h "efb9d5a0c4a622495dd0f6e03e65ecd4e71c0c21",
    h "0ad6d7dd3470f8fdd0f22d5290a71adb1a0174f8",
    h "0e9270611ad6b795c570c17ba52963c043109196",
    h "e70f699c999d5d29f9d066a5a1b30537fcd00815",
    h "fbfb7ed6e426af733b8f00acf0dfcf98d271e9c0",
    h "c97cd80a02c0daf91f7a36bdc7d4e2bc5f08840c",
    h "199c1148515b3b4bb7667e0a774d4cc0e555e85d",
    h "6a377610eee6bc7e7a14a2f1544e0b2ca925ba8f",
    h "ba6ddaa96016f4cce39c03e69f4eeea072402c72",
    h "ce18ebb147197ed585f2881319ddb3f68765066e",
    h "b54139e7954d1121532ce4cf5cc3bf77fff6a19c",
    h "94425e4c1ea27d79d83257635ccb3b59667715a1",
    h "bcf196c5c6cfe328fc67f220d4a1aec49ca7dca7",
    h "d389cb287fc8cda4e20c5459dc31e626de1eb0f1",
    h "c9156de6adfb9657622761c2ec537ef444a9a098",
    h "1d2a2e1357b74ecd17691c8b8b8bb693d656b14c",
    h "0b74273c6a8cee8e2511b21772e8f054e653e83a",
    h "727fb5e2a1f5b40ffcbb66d9c2fe068a0a2fcf1a",
    h "c0cdd7229ae7be52f3abb5ba9ab65c82a3df70cc",
    h "d63f5173c36df4f1086529962528efea6f05f95a",
    h "7caf441484fee46100181929c8bfca365089724f",
    h "bbec9d624be989992e4bed78a74cb2a2a6be43b7",
    h "7cedd1d04296c9282213dc907a6f0137e2eef724",
    h "64fdcda1434b684989cd1c9f64b05867252d571c",
    h "f94ff6bd2fb7cea606ae81d0ff778630755a04e0",
    h "03451ad11e2d5a49dfde54e9a4c723de57a648c6",
    h "b36f4b06c5c2f4416a21cbf17bc7de522a81c644",
    h "7b5527c7a6ecc7f3c7f05ea3d3b862bdb821b074",
    h "38a5d47e03d2db8454599300595ca6592d35ff1a",
    h "3aec1c667209b511c2fab6def9c8532da7e80621",
    h "e0855ec930d57f323d5a65a6305432dd370c2e2a",
    h "a60c4bd4f720dc679ba7e1846d0464c4585dc9ff",
    h "4f08a85fcb04f39b740eb186ab5fe49da73e722a",
    h "97e7ddc710b84fbc951d98ad6bc684ddb22c7c77",
    h "8d7fa4e5a9fed12d2613ca6073c9df00ad84680f",
    h "64846bdbddcf60c7a6abdb13a1b8d355f5b446ca",
    h "b8fd0a6733b13dfbd6eb6ff5a9473880d85dcf27",
    h "f04f55ff686b2a5b195722fbdc37a768a5662fe9",
    h "e91b4a024e785369cd03e194ede6dea8a2d8b3bc",
    h "1de735426a8a654a4185884641e2ea373cc379d7",
    h "356c05678e490e4a610bdc5b76dd96a97db20ba0",
    h "b2dd12d7ebca12038125d958c39c066d58ff0dae",
    h "04ca17999f66b5b388ac58fe080ef250341caf2c",
    h "5d52e4837bcbd8a6be390c53f9b68febe82c0bac",
    h "6817c1fdea01d2b203852196bddf188fd46b89c2",
    h "b6359ecba45dbc7bc44e9dbb61741136dc4c0048",
    h "d138d4efe8b2951790f8e0d22ffc27aae949da47",
    h "d5f5274daa853ddd42c33e42690c5ebc20995d54",
    h "46127459ef4fee9920b9adbd67ff9c174ba01a8b",
    h "9ffc8cb5b3e371cf5013cfedd31388cf0701e2d1",
    h "a05b74b369ab7b06d8fcd18740b575ac8929716b",
    h "a520daf64a51119d7729f88670e93cab27f674f8",
    h "8b7a94e8a04bab21bcfcf0c0d49ca37a1f6da8ec",
    h "8d890fe636bf7fed03cbb877505b0ecbe64cd873",
    h "8187b11101d4f8617513650e653da024ce24b50b",
    h "e114df55779df32a5d7fb33c749f0fad110b1b56",
    h "c03433495541be7589a2b43f711f87168c2ecaa4",
    h "47f9e2ad0c4c91117176d648618225cda78bece0",
    h "5fce7afe862d74ba6d88146c89e8f8b26063aa0c",
    h "291cbd0f4f83ac3d06b89169b3543bc9fa87808f",
    h "f1f44983cbddcc41a1c5d1d0f7c1a740b9f75623",
    h "e3af9e9f70f229a2447143bf5cc2c3c0f6a6b004",
    h "5565fb731317043b622369af893c774101ac5556",
    h "3a42d8111f97d745f8f0d765f76701bf313d185d",
    h "8f357799dac598ac103144c6c0262d599911ad19",
    h "f983ba06cdadb426f46c6965cdf2dbb06382039a"]
  ngroups := 3
  evs := [.grp 0 4 [6, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [5, 2], .look 1 1 2, .grp 2 2 [4, 3], .look 2 1 3, .look 2 0 4, .look 1 0 5, .look 0 0 6, .free 7]
  gates := [⟨false, 56⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "03df113056f52f75f2b6b973cac1cb59fb882406b84d709f847f47c80f4ea15357"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14e9a599d8ad5241920ee38346a8745d5502a9616214c58ce13a201041105fe6b75d82fd54b1e5072fdf14fb4ca1d1d15749306ed4edc7823d453787f100711417af25749c83b504a276030135bf3ba08c33d7c6140ac6741279b205f52101b30355b41d69a2079ac214158c58d7933c13a22ec669136780cb36c223fdca1470e0ebd1be6ff9d16aba4ea6271d5323835c2a93143313a7f822f52126c5d2a03774afb92bef9d09a714b77fc910ce6029e5a1f8c6a50a8f8bf6eb9d45e4148387b3c4f9e9bb612a6cdd368ee669ec6b674f3014731f0742a55ed9106a625422c32565c3418d4a951484c8b424a17ff49fad99d1e5a620f388c49da450144bc3bde306082eaca3264924ba7f9899aefec06114314e580cb9f033af0872695c11541348b2ca564a14772676a4a94a384a61600ac3e897a69bf7037b7214583ff7f700848626019c4438ceefca525b5d99cf14849ccd5e23aa83b600f0ae59654508715813bc1914b1da3e7a045c2ac96cd3544a7c4b79d8e9db2d1d14e8c947f681041804b3c262a21f7d3e28ac66826614149a9a896a48e7ed46220b9356cfd39cb7b5ec31146c10f9d3a7197fd81783f2707d539b19a7b49a6c140ce75baad1e74b74ba6f24ec954686d0138a254b14a0e436611969165fd7b3e0808ade5dea8786814d14406bacd5b330cd36a416a0a9d7ff5608dc679c7814dba9b08d97ead6f6083fea6cefe31203d5b0360214a45223b9a3bc7c3eb44d7046bd34430662f04361143ddc9ecabd305ab602da9351e9f023a75f02fc6114aee782ec98f42cdfe6c4e860b4604f59100890b814f2dc115692d631fb8543c8d7a4e67b62424a31a2148a3c663ac121102d03af26839af1c5e30d99f7771444a474d6e7a863ae4205cd850d003ca976ea2661145746701881b68717c34f76aa17699e33ff41d845145e0cb44fc23443fba9fa43f5d796a01d6e59936d149fa18acfc75499f4be9747c3506a312f7f6262ba147efdfd9613156dacce7c04e86080442e860194521492b94e995a6e234781daf93fa49e5d0751e8cce714396c6f3b574168388a27a6be6b644e33595cb7f714cb29f94baa50ccef4900f804cc524065da45682714aa6f471b6fea5696092544baaf24f2c7734422df1496dfcf262ee037b8772178cbcc19ea5442afb5c514cca27978f5bd6acba3e8fafa14c3ec14336d74e314035e5e040419dd5bb0df604186cffafb353155a1147685b290139e08fa1a9b098924bce20188c826b914c6396c8c720c4ef2f983b8ecbf859c179615be8114b3eecc3d9894242327de083fc7962dc45a808bb2146e96f1270fcd7fa855dfc0e99757445151d034ca14705865b6632ebf48f627ac45a8df575146ca845614efb9d5a0c4a622495dd0f6e03e65ecd4e71c0c21140ad6d7dd3470f8fdd0f22d5290a71adb1a0174f8140e9270611ad6b795c570c17ba52963c04310919614e70f699c999d5d29f9d066a5a1b30537fcd0081514fbfb7ed6e426af733b8f00acf0dfcf98d271e9c014c97cd80a02c0daf91f7a36bdc7d4e2bc5f08840c14199c1148515b3b4bb7667e0a774d4cc0e555e85d146a377610eee6bc7e7a14a2f1544e0b2ca925ba8f14ba6ddaa96016f4cce39c03e69f4eeea072402c7214ce18ebb147197ed585f2881319ddb3f68765066e14b54139e7954d1121532ce4cf5cc3bf77fff6a19c1494425e4c1ea27d79d83257635ccb3b59667715a114bcf196c5c6cfe328fc67f220d4a1aec49ca7dca714d389cb287fc8cda4e20c5459dc31e626de1eb0f114c9156de6adfb9657622761c2ec537ef444a9a098141d2a2e1357b74ecd17691c8b8b8bb693d656b14c140b74273c6a8cee8e2511b21772e8f054e653e83a14727fb5e2a1f5b40ffcbb66d9c2fe068a0a2fcf1a14c0cdd7229ae7be52f3abb5ba9ab65c82a3df70cc14d63f5173c36df4f1086529962528efea6f05f95a147caf441484fee46100181929c8bfca365089724f14bbec9d624be989992e4bed78a74cb2a2a6be43b7147cedd1d04296c9282213dc907a6f0137e2eef7241464fdcda1434b684989cd1c9f64b05867252d571c14f94ff6bd2fb7cea606ae81d0ff778630755a04e01403451ad11e2d5a49dfde54e9a4c723de57a648c614b36f4b06c5c2f4416a21cbf17bc7de522a81c644147b5527c7a6ecc7f3c7f05ea3d3b862bdb821b0741438a5d47e03d2db8454599300595ca6592d35ff1a143aec1c667209b511c2fab6def9c8532da7e8062114e0855ec930d57f323d5a65a6305432dd370c2e2a14a60c4bd4f720dc679ba7e1846d0464c4585dc9ff144f08a85fcb04f39b740eb186ab5fe49da73e722a1497e7ddc710b84fbc951d98ad6bc684ddb22c7c77148d7fa4e5a9fed12d2613ca6073c9df00ad84680f1464846bdbddcf60c7a6abdb13a1b8d355f5b446ca14b8fd0a6733b13dfbd6eb6ff5a9473880d85dcf2714f04f55ff686b2a5b195722fbdc37a768a5662fe914e91b4a024e785369cd03e194ede6dea8a2d8b3bc141de735426a8a654a4185884641e2ea373cc379d714356c05678e490e4a610bdc5b76dd96a97db20ba014b2dd12d7ebca12038125d958c39c066d58ff0dae1404ca17999f66b5b388ac58fe080ef250341caf2c145d52e4837bcbd8a6be390c53f9b68febe82c0bac146817c1fdea01d2b203852196bddf188fd46b89c214b6359ecba45dbc7bc44e9dbb61741136dc4c004814d138d4efe8b2951790f8e0d22ffc27aae949da4714d5f5274daa853ddd42c33e42690c5ebc20995d541446127459ef4fee9920b9adbd67ff9c174ba01a8b149ffc8cb5b3e371cf5013cfedd31388cf0701e2d114a05b74b369ab7b06d8fcd18740b575ac8929716b14a520daf64a51119d7729f88670e93cab27f674f8148b7a94e8a04bab21bcfcf0c0d49ca37a1f6da8ec148d890fe636bf7fed03cbb877505b0ecbe64cd873148187b11101d4f8617513650e653da024ce24b50b14e114df55779df32a5d7fb33c749f0fad110b1b5614c03433495541be7589a2b43f711f87168c2ecaa41447f9e2ad0c4c91117176d648618225cda78bece0145fce7afe862d74ba6d88146c89e8f8b26063aa0c14291cbd0f4f83ac3d06b89169b3543bc9fa87808f14f1f44983cbddcc41a1c5d1d0f7c1a740b9f7562314e3af9e9f70f229a2447143bf5cc2c3c0f6a6b004145565fb731317043b622369af893c774101ac5556143a42d8111f97d745f8f0d765f76701bf313d185d148f357799dac598ac103144c6c0262d599911ad1914f983ba06cdadb426f46c6965cdf2dbb06382039a028f007a01777a01737a6f94947a029b007aa6887a017379a9887a017579a9880286007a01787a6e94907a0295007aa6887a017879a988017f7a017b7a6e94907a0291007aa6887a017b79a9887a017d79a9887a017f79a9887a02810079a9880283007a7a02840079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201388878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2103df113056f52f75f2b6b973cac1cb59fb882406b84d709f847f47c80f4ea15357ac"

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

theorem shape : lock.gates.length = 8 ∧ lock.pool.length = 113 ∧ lock.ngroups = 3 ∧
    lock.evs.length = 11 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion and
contracts 5, 7 and 8, and every function `rip` for `OP_RIPEMD160`: the witness by name and one last
item; the walk of `ilock.run` takes every event, each position's opening and each group's tag giving
a different entry of the 113 commitments; every join holds; every gate's four checks hold and
`T` has exactly the gate's length; the last item verifies under the key; the 9 script codes are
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

end TagFirstLevel79

end Gate
