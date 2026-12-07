/-
TagLevel8: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The layout of 8 positions of `research/tagfirst/README.md`, branch `pqai-btc-tagfirst` at commit
33dbd7b, built by `ilock.script_of` through `irun.ILock` from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,686 bytes, schedule `AlBllCllllf` with joins `232`, 8 positions that ask [56, 59, 59, 59, 59, 59, 59, 59] bytes,
113 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagLevel8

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
    h "0e920bf2f13f76d677e2ef6e0730c66263ab836e",
    h "f5f6eca5ec569fd6ad22941a52746192e9fcc9e1",
    h "fa5f2a808038c20ffde6cdc2505d78b469c6b150",
    h "472ed9feb1093b97db1a5b70ab752e238702f146",
    h "22c265eca052fa1dc1ccbf7263ee4c9b4af6ac6d",
    h "4067a540f03044491ecd320e6f59c67dd76899c6",
    h "1506a7ce955e6c8b9fb488680d22de3559259d9f",
    h "6b28929fa714afde031eb1de47375cf0cf6576e1",
    h "0a62bf69691d14dfa234b125775ce72ea53c1c3c",
    h "1e266e1b08dc6d0cea87a627f35b415a8a20d8f2",
    h "c8262faf7f9a8fd70693bf7c777a498c8e1abf47",
    h "4e9b27ff6b1aaeebda42cef7edd9b8822c1838d8",
    h "06e347f44aacbec7090829430bab898c7cb876e3",
    h "bf2ec1ab6ce4971e85bdea3e9a1a457c53c8e938",
    h "8b2dc78503d32eda12efd4fa178840a1f5eed93a",
    h "de9c3589cc18692f401b0ea7b0409a5ed37dcb25",
    h "702ed7af71936b786ad249d73c9d9f33d462a850",
    h "aea3a4ecbac54bbde69d0a095961af2d7507a5cd",
    h "f8982ffa5d4316eb607e863ddee4a0d7d997620c",
    h "85fdc7e70f24bb5ee1f12003881bde2885d0b6c4",
    h "e7b45a779c84e49aba72a379a21ba9084699ee46",
    h "13cb1a231beccf233268b6b7a123e2b8e0bba53a",
    h "86f1998df29350358ccb208a806e88c39522f85e",
    h "412a1506be978a2e19c4365c6772ba3d24ecaf4a",
    h "036c6386e8823489dc9aa662e64c33ae1970fd42",
    h "142be55ad711044f2b82c9e6f72b9d23d30a78be",
    h "ec118db98dee03dcb0a51a2be7c8c184c2bdb59d",
    h "2563caec65498d5fd442f365cb9c0a0197d87b45",
    h "28b93483f015786c83a21368be3633ef996378ba",
    h "a006c4957a1ed007ee6b3015c07d70dbf2983080",
    h "ad4d12979be634545ed6f16c98147b8c8bdd8cc0",
    h "b739ac6762d567a7cf038615325811baaa067bfa",
    h "39e1db26d45372117d32bdbe2e400240c65e8185",
    h "bc00ed0007a2d2dffd1f0a167855abd12720cc3d",
    h "4fd94e0216e4d1a19816ee6967e73bd58c3ecf57",
    h "95a38457cad17a132078327f9f24e83a0c326f91",
    h "749673645d739192ce4fd3484d28665171ef33a0",
    h "2f10548160f53ada7cc12bfeb275b9f08928bd45",
    h "a6b720cf4b764fc8aa94e3c94897811841142f54",
    h "38914fe0f3eacccd13d9b0a08237a4cca4d328f4",
    h "e7b04bcd68d957946e95a1b72d140ee68f4a43e5",
    h "f9092737d21a4ee7b8941e6561e5ad6edb4ae952",
    h "dfaee79aabb65259e039e0a87f31d6c69a46f814",
    h "c212d822cc3a079f87893a5d84f9c52539ec6ebc",
    h "e1ee7b6635f9c3bd0a9545d2ab303e2f97d12265",
    h "a10f6ebfacd5b1fbe4606a8c6711b3b0c857c22f",
    h "0f51d24c0f152b6387db5dff122f468fd033347d",
    h "b75cd49a8db56f005f84b08675dceb04222baaea",
    h "3790b4e3daa893ef7961e0726be17fd94caf2601",
    h "fa49b2085422a0975e71b884871e19e908a3d83d",
    h "5fb462a85fc77d7d82900473a2ca2d300ee853e4",
    h "b0d74e079c150a3fa99cd9cc8d5d7c31e6964b11",
    h "fdf6972708aa7256248a69024b575a14aa378762",
    h "873aa07b7ae78e9e136d629ba8d334541103d766",
    h "32998eec8cbf4f1a34820e0cd43f8c21cf4e4c88",
    h "bd4174ba0eff00805c86bf86d0be84caa2defc79",
    h "dacb9590f8789e85c08a39c8b0200944129d03a6",
    h "082183460e34c4bd3808ec2b84e33324b6da156e",
    h "bccf4c475034b6afb8dd93e0db16f231158f6b6b",
    h "7caa139c642499551a667cd3495bd7204a37883a",
    h "483d8de456aea94981ab8a455cba13fe4c72467e",
    h "a0dd77a44cf17de81d77b4ecef113e744cf4a26b",
    h "c96f3439de0fe5ba5949f9ab58d27cd2b477e4d1",
    h "7f2b37af11c31d9d96e1f748b4f718e97b4119d8",
    h "5a4abc20f0a0759a4ba0a6625cb28d2dd2c3c967",
    h "f195e3a76eb76efe26ca5b9f6c68e62ac3c9b99f",
    h "c575054018577e0d6d754ec4b7b3ef9c378c5703",
    h "eac6d37d830496455611ee55b0606f9fb2867464",
    h "c5b2356ed45a0e628683fa9a7006bd3a8a055789",
    h "6dd49b80f88f748ee77d7668fc223235eff44314",
    h "83ac83ffaab91c9fd5bcebaf391ede5224804844",
    h "33e02d2539860970c763a3a52d4b9d5cfdf45a6b",
    h "51c5ccda71fe9a02c0f8052c6b10f0f760abb57a",
    h "c3c7fa09b3cdce5961348e9f56958e260379c7a5",
    h "d53fd50597422ef17d0c7165b014c0559ca20947",
    h "cbf58f412a0f67fc56e2c1b1b11c133a00c0b080",
    h "f3b9a0c233968f2dbc8e57c593b5dec7e5596ba0",
    h "97167a15be1462d1d0f53a5e5a21b57492dcee58",
    h "d4e30ad19cbeb11ee7e63031f1ffa2e60fcb1202",
    h "e927fe29c5b0fb7ff21ee36d90886e951c7e0d8d",
    h "a0c1ae4d613a6e96e5dc9d851e69619ba099e9d6",
    h "f049c82c319b1d58e516d7af5e5a1e788ba8390b",
    h "730b9884dc631ea246732c62b99627d976497682",
    h "b4d64c6ce1db396362e207eadffadb6adfb5a23c",
    h "9ac57d4c1fde7924c17b488de38e32e7767b459d",
    h "b0d4729c3e66cba3b6edb7d12a3da01ae51d6c7e",
    h "7267bfe3280a0807a55e2eb55bde2b99299889c3",
    h "a48a2210c189efa5ebd3e77cd5a84fd326faa7c3",
    h "9f8aad9e48dea2b62cc076a41b8765712421e0f7",
    h "e8d51b7badd0993f5d221f8b436bec1b72acc135",
    h "52229a0b2336ff04c04c5fb83962ec192f96c295",
    h "fca57b2733b4a40eee328ab114819a22bf37279c",
    h "a6692ad3c080ed3799ca1fcc37f144a33dc0737f",
    h "138fb45e90919b821c03b166777919e06c72e235",
    h "31b33db6c66da855297fa7c006a8be8fdc81a68d",
    h "df814f9b7f0ee51e482561525bf3264e80fdca68",
    h "1d4735a0817a30e178d5a9aa0ecb1f09a8bc54c7",
    h "955ba6076cb2ee33aaaa5a9241b07a844801ebee",
    h "8449ed79a5c75e8f8c15a3c2cd22548c773a92e7",
    h "7d8fd4045f32f0636621cde3df802bf2e4881db0",
    h "fedcfae8710210625c265a9ee66a16326d733f48",
    h "c05adc72ecc7b78fbac324f5a40c290be88171e1",
    h "665c461e2457e5da49d78b63877a63845a85cb9b",
    h "e59fb511eb89e6ad0ae1fd8ed4f7a215abd45cb1",
    h "5c5847252ff3c29268bac5d04867c3c09d8e08c9",
    h "4e9b2aee6ef5859e16e3735cd807bddbe48526da",
    h "9af36fdbbfad769a2c5d64458de5c32413ae0664",
    h "82894bda1c99d0738d3674d714e7d611f39b5e42",
    h "71fe01a2a86cbe235806f555db63d77a1a7a5392",
    h "1b852fa7fc158cb1ef8999f9ad9e3dc5f55f945c",
    h "ca61624f70ca245bb0944d00b2502b218175cbfa",
    h "e1adc6a4cba404a9b80f47735155dc0906c2dcd5",
    h "2af8f66420f7d3769edd76455006680f35ca2388"]
  ngroups := 3
  evs := [.grp 0 2 [6, 0], .look 0 1 0, .grp 1 3 [5, 2, 1], .look 1 2 1, .look 1 1 2, .grp 2 2 [4, 3], .look 2 1 3, .look 2 0 4, .look 1 0 5, .look 0 0 6, .free 7]
  gates := [⟨false, 56⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "023cb981a5dbd00cc0389a73ee37c0f498ff2356cff99dfb1b90a70eb2396da1f7"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "140e920bf2f13f76d677e2ef6e0730c66263ab836e14f5f6eca5ec569fd6ad22941a52746192e9fcc9e114fa5f2a808038c20ffde6cdc2505d78b469c6b15014472ed9feb1093b97db1a5b70ab752e238702f1461422c265eca052fa1dc1ccbf7263ee4c9b4af6ac6d144067a540f03044491ecd320e6f59c67dd76899c6141506a7ce955e6c8b9fb488680d22de3559259d9f146b28929fa714afde031eb1de47375cf0cf6576e1140a62bf69691d14dfa234b125775ce72ea53c1c3c141e266e1b08dc6d0cea87a627f35b415a8a20d8f214c8262faf7f9a8fd70693bf7c777a498c8e1abf47144e9b27ff6b1aaeebda42cef7edd9b8822c1838d81406e347f44aacbec7090829430bab898c7cb876e314bf2ec1ab6ce4971e85bdea3e9a1a457c53c8e938148b2dc78503d32eda12efd4fa178840a1f5eed93a14de9c3589cc18692f401b0ea7b0409a5ed37dcb2514702ed7af71936b786ad249d73c9d9f33d462a85014aea3a4ecbac54bbde69d0a095961af2d7507a5cd14f8982ffa5d4316eb607e863ddee4a0d7d997620c1485fdc7e70f24bb5ee1f12003881bde2885d0b6c414e7b45a779c84e49aba72a379a21ba9084699ee461413cb1a231beccf233268b6b7a123e2b8e0bba53a1486f1998df29350358ccb208a806e88c39522f85e14412a1506be978a2e19c4365c6772ba3d24ecaf4a14036c6386e8823489dc9aa662e64c33ae1970fd4214142be55ad711044f2b82c9e6f72b9d23d30a78be14ec118db98dee03dcb0a51a2be7c8c184c2bdb59d142563caec65498d5fd442f365cb9c0a0197d87b451428b93483f015786c83a21368be3633ef996378ba14a006c4957a1ed007ee6b3015c07d70dbf298308014ad4d12979be634545ed6f16c98147b8c8bdd8cc014b739ac6762d567a7cf038615325811baaa067bfa1439e1db26d45372117d32bdbe2e400240c65e818514bc00ed0007a2d2dffd1f0a167855abd12720cc3d144fd94e0216e4d1a19816ee6967e73bd58c3ecf571495a38457cad17a132078327f9f24e83a0c326f9114749673645d739192ce4fd3484d28665171ef33a0142f10548160f53ada7cc12bfeb275b9f08928bd4514a6b720cf4b764fc8aa94e3c94897811841142f541438914fe0f3eacccd13d9b0a08237a4cca4d328f414e7b04bcd68d957946e95a1b72d140ee68f4a43e514f9092737d21a4ee7b8941e6561e5ad6edb4ae95214dfaee79aabb65259e039e0a87f31d6c69a46f81414c212d822cc3a079f87893a5d84f9c52539ec6ebc14e1ee7b6635f9c3bd0a9545d2ab303e2f97d1226514a10f6ebfacd5b1fbe4606a8c6711b3b0c857c22f140f51d24c0f152b6387db5dff122f468fd033347d14b75cd49a8db56f005f84b08675dceb04222baaea143790b4e3daa893ef7961e0726be17fd94caf260114fa49b2085422a0975e71b884871e19e908a3d83d145fb462a85fc77d7d82900473a2ca2d300ee853e414b0d74e079c150a3fa99cd9cc8d5d7c31e6964b1114fdf6972708aa7256248a69024b575a14aa37876214873aa07b7ae78e9e136d629ba8d334541103d7661432998eec8cbf4f1a34820e0cd43f8c21cf4e4c8814bd4174ba0eff00805c86bf86d0be84caa2defc7914dacb9590f8789e85c08a39c8b0200944129d03a614082183460e34c4bd3808ec2b84e33324b6da156e14bccf4c475034b6afb8dd93e0db16f231158f6b6b147caa139c642499551a667cd3495bd7204a37883a14483d8de456aea94981ab8a455cba13fe4c72467e14a0dd77a44cf17de81d77b4ecef113e744cf4a26b14c96f3439de0fe5ba5949f9ab58d27cd2b477e4d1147f2b37af11c31d9d96e1f748b4f718e97b4119d8145a4abc20f0a0759a4ba0a6625cb28d2dd2c3c96714f195e3a76eb76efe26ca5b9f6c68e62ac3c9b99f14c575054018577e0d6d754ec4b7b3ef9c378c570314eac6d37d830496455611ee55b0606f9fb286746414c5b2356ed45a0e628683fa9a7006bd3a8a055789146dd49b80f88f748ee77d7668fc223235eff443141483ac83ffaab91c9fd5bcebaf391ede52248048441433e02d2539860970c763a3a52d4b9d5cfdf45a6b1451c5ccda71fe9a02c0f8052c6b10f0f760abb57a14c3c7fa09b3cdce5961348e9f56958e260379c7a514d53fd50597422ef17d0c7165b014c0559ca2094714cbf58f412a0f67fc56e2c1b1b11c133a00c0b08014f3b9a0c233968f2dbc8e57c593b5dec7e5596ba01497167a15be1462d1d0f53a5e5a21b57492dcee5814d4e30ad19cbeb11ee7e63031f1ffa2e60fcb120214e927fe29c5b0fb7ff21ee36d90886e951c7e0d8d14a0c1ae4d613a6e96e5dc9d851e69619ba099e9d614f049c82c319b1d58e516d7af5e5a1e788ba8390b14730b9884dc631ea246732c62b99627d97649768214b4d64c6ce1db396362e207eadffadb6adfb5a23c149ac57d4c1fde7924c17b488de38e32e7767b459d14b0d4729c3e66cba3b6edb7d12a3da01ae51d6c7e147267bfe3280a0807a55e2eb55bde2b99299889c314a48a2210c189efa5ebd3e77cd5a84fd326faa7c3149f8aad9e48dea2b62cc076a41b8765712421e0f714e8d51b7badd0993f5d221f8b436bec1b72acc1351452229a0b2336ff04c04c5fb83962ec192f96c29514fca57b2733b4a40eee328ab114819a22bf37279c14a6692ad3c080ed3799ca1fcc37f144a33dc0737f14138fb45e90919b821c03b166777919e06c72e2351431b33db6c66da855297fa7c006a8be8fdc81a68d14df814f9b7f0ee51e482561525bf3264e80fdca68141d4735a0817a30e178d5a9aa0ecb1f09a8bc54c714955ba6076cb2ee33aaaa5a9241b07a844801ebee148449ed79a5c75e8f8c15a3c2cd22548c773a92e7147d8fd4045f32f0636621cde3df802bf2e4881db014fedcfae8710210625c265a9ee66a16326d733f4814c05adc72ecc7b78fbac324f5a40c290be88171e114665c461e2457e5da49d78b63877a63845a85cb9b14e59fb511eb89e6ad0ae1fd8ed4f7a215abd45cb1145c5847252ff3c29268bac5d04867c3c09d8e08c9144e9b2aee6ef5859e16e3735cd807bddbe48526da149af36fdbbfad769a2c5d64458de5c32413ae06641482894bda1c99d0738d3674d714e7d611f39b5e421471fe01a2a86cbe235806f555db63d77a1a7a5392141b852fa7fc158cb1ef8999f9ad9e3dc5f55f945c14ca61624f70ca245bb0944d00b2502b218175cbfa14e1adc6a4cba404a9b80f47735155dc0906c2dcd5142af8f66420f7d3769edd76455006680f35ca2388028f007a01727a6e94907a029b007aa6887a017279a9880288007a017a7a01767a6f94937a0297007aa6887a017679a9887a017879a988017f7a017b7a6e94907a0291007aa6887a017b79a9887a017d79a9887a017f79a9887a02810079a9880283007a7a02840079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201388878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21023cb981a5dbd00cc0389a73ee37c0f498ff2356cff99dfb1b90a70eb2396da1f7ac"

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

end TagLevel8

end Gate
