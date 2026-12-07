/-
PinLevel85: the P2WSH lock with pins, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 85 of `qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit 36660a8, built by
`script_of(coms, pub, limits, k)` from the public test label 'p2wsh pins check'. Its
secrets follow from that label: a test lock, never to be funded.

2,402 bytes, 8 gates that ask [55, 59, 59, 59, 59, 59, 59, 59] bytes, 99 commitments, pins at the first 5
positions, no clamp, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser of `PinsBytes.lean` on these bytes (`decide +kernel`, no axiom). `sound` is
`pin_bytes_chain` for them.
-/
import GateProof.PinsBytes

namespace Gate

namespace PinLevel85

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
    h "47a5d4bca7e77180f9415ac4a3addf635332fb6d",
    h "30f6b4e92d1019748ae9a3047d29c581de4c055b",
    h "dbabed2b09895faa0cb36b1c0d0a58abdd05a802",
    h "55db112baa557a3e193a648fb731e88d4e4c4aa8",
    h "4cc47c798af4abdf031f923090edd9f2c671a740",
    h "7f2299972226d8da831b1bf9292d50b9d0410029",
    h "b83b8773567242bc1fe9f13dc9b50d1eabae57ef",
    h "a32b64f680ec1afbb557e997537bc691f4b48daf",
    h "9c6bc122bc98c40457022451eee417e90e6bb272",
    h "d6e48a5eb4f42c0f6d4fc7fa25d5298267e089f0",
    h "38f781ce1737c91fb1ff2bb5eb03c48d19165f8c",
    h "330a9f416ec2025fb2c7a90099abe1191d594772",
    h "c45db7c2695bf42ba7a68003ba62d3f430980429",
    h "46901fec0a01bc6ec8d30381d5b19ac4523b048c",
    h "19b2d62463a979d9f3f5d551e189efc6da11f91c",
    h "5babe60def39c4f33e448dd8218b86997906fd97",
    h "7c9fc92ccb55bf22165def99885dfef9b30db8d7",
    h "1cd8c5a21d1ebdfcb8e7adeae001aaf49d398d71",
    h "28ad0eda5e50e7b1c513cf061c844d4c2de7387d",
    h "7a5e4482abc0246b0fdf49daa6d752b44743c4c9",
    h "39729107456821f547d72fb2fe21f9058f748e62",
    h "6ee3c3f0d52b23a528bf58e186146c683d8e8cf4",
    h "ae2590abf9493e078f847b4086c0f860c6e7f095",
    h "82085a4bdc636cbc676bf8d9a5c6481714a54727",
    h "88254c9ee996df157fcfd747174df7f68468dd63",
    h "06c05fe1816b37ff863a53619c1e57cca3bf3b52",
    h "ce80368247b82d11a754a2424043bd7ae8822b34",
    h "0d53e2e838eec006d6d977b84b0f2dc5b187764b",
    h "16c37ce881ed900ff132f69bc44c0e13bc4a68f7",
    h "2acd7c9a80f832e91c9d4259fb4f9d4fea139b92",
    h "e328c2c3e589c092150183e3263552ff6659986d",
    h "b32a32702b33b7ab5d2a81bed787e4339847e75f",
    h "fd687626ffaac7ac3cc53e9f0d281857795a1d88",
    h "0332d320ca1edb982b3f1522563f0d6a1cca0eec",
    h "96f69b08b6abec5d04519bb4896ec629614c13a4",
    h "8dfda787c29b5b412aa52b5ee5783080d3d53e08",
    h "b75b099fd26b77ae243f0a395dd4fecc4d16ab74",
    h "ca196f92a27df89db6bc5aa02dcb82c7d562c616",
    h "bb01aff4d1d7ab4c2315d9a5a7e8222d6c5c0217",
    h "bf38a0fd15bfcab1ed7871134a41a635a70f1bf7",
    h "8efa112ff21b6d77047771a99235bed2f0bc2f1d",
    h "db2e88a142808fcd6f54f1aa8fd155e5504dc6af",
    h "2e1cd3ef5b53df51619c943789ab9f04402be084",
    h "5eea5e8d76317c6d7f0413f0335673dc57181bef",
    h "6d024279a40c78e3737eb4f0a4bdc36f535ece03",
    h "be5f56a2fb7249cc96cad4163e292cfaca325aa4",
    h "d5a050b30bf4039b2ceccce256d1f65cce57b92f",
    h "c00fbd362963ba8926fd979bcb342af78e51274f",
    h "e783d4fe677f4cb1320a2c53c9db587a697f5a57",
    h "dfcfa328b19066e4dff6371c221eaeecd5b2ae4e",
    h "b59a6725c815273784f719e1f53c463e37f4a2f9",
    h "8c028c96ea7e63651b26dd49c0f4297689b26f8f",
    h "f5d6558a8a0a1cd9d13ad848af0f9f81f60d2a86",
    h "b22639b0b462e1349475d775e24456ff6866b2ce",
    h "c30d61c989f201d6adef1388451c482b5cb41075",
    h "6c754627ee286910b6ff3cffdb2474ce80c887a8",
    h "2b79eb3dacd19531b939e9ab74d32fd2b960f1ab",
    h "47978767c566a16f3c30c8e91c55cae7785dddd7",
    h "ac04293384a1a6d9358f26d7fcdd7f5ec506e7d7",
    h "0da456b225f093e8e6afa88c9907306b889a5d2f",
    h "a17b240123a105f76ac068bb98e1c1d0b5a5480b",
    h "a3f886968d3af75efa65c4af6b92c00169f46204",
    h "4df613f8484ae360c58c62f3f2566a539ea58acf",
    h "e52ee032ceb813311db5519b6268c5fffbad0c2f",
    h "b19dfb57c7091669810a2804b19c9294cc5ba78e",
    h "045c5f336656fabf381afb381f3bdfeb7a43d8c4",
    h "30339c219cdd16bb9ab8d27d2d922f6cea5a4720",
    h "72218ebb5685bf70144e6078a354aa1edab90397",
    h "d5e7494af02f0ef94da72faff281b2f338bc7c9a",
    h "75972306cb76a472a7a9ccf6d23d02d725e940b6",
    h "49c4cb85c71d66eb1ce45694fae35a038ccf2221",
    h "d9447ffac8da9eeea47cba6e21fd871223f5f045",
    h "c700491d1a638e47e757f06f7134fcc0e62c1645",
    h "4ade817e18c7c4c3cb08bf2b696934a3f0c792de",
    h "b4ebe29a6f4726c62fd19ed23b11734ff5d9152f",
    h "3bc4fc5fd4b8e67137915babcd7b27b905ace391",
    h "ef90d7f8cb7ed91977d74eff0ce7a696bc8acaa4",
    h "e8b3a47ea04a4ffa7dfee599c43fdeb1a0c08386",
    h "1521cac51070eaa325b0b492d8bac6929543d7a8",
    h "e210d70362fa6369f35a67d8de9d5fcc5677efc2",
    h "32dae324cf64302ac4df1b134e9f35a189eea4cb",
    h "ca67d72de6553d725315f117f930ee1d5acc0c18",
    h "ead9f0747b62d2f3a6b0de4c5d09bfae51b50e15",
    h "0eb0c56652322e46c66fcb74d58b9309f2651f59",
    h "065667d9cffca0c9944360f7ba5ea46383484122",
    h "ac21d95db50216bbdb1ce1c9318988d3f3b90585",
    h "d992705748a228eca9228a1ab4df2e43eceac1f6",
    h "fc9c095eff0acf17f5bdd8ed2408509e54902164",
    h "aa8b4e5b22761b3494de7e5697af482de92932cf",
    h "d48bc89d36f5b6061a97fe38a90544e5ad7f7ca6",
    h "a28f79dbb15e2d25baf020832b562276bba2ac56",
    h "e0422c4c4130469cfe77e7730bf68dbc088758dc",
    h "1bc0db576fdfbd61fd32a05f2e341255a8ede334",
    h "e90302ce9772b4bd99146a90575d188816415804",
    h "c15394a735f20fedd9622fd0149a1ac049b31749",
    h "5e820ca35fa8fa295f91b0b545b2ea42d495c2e8",
    h "6402e226a97534d08acd710d95c69e1781b53ca4",
    h "c6f4634cd0c90e92824b7f6e182e88a29275e628",
    h "0b6dd1b7113ed17fc84e7290403c9ca165ef5b02"]
  k := 5
  gates := [⟨false, 55⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "029f89741ca3f8a7593919e4f47d907ddb3ff125a2df22b1803295c346e1a2773a"

/-- The bytes of the script. -/
def script : Bytes := h "1447a5d4bca7e77180f9415ac4a3addf635332fb6d1430f6b4e92d1019748ae9a3047d29c581de4c055b14dbabed2b09895faa0cb36b1c0d0a58abdd05a8021455db112baa557a3e193a648fb731e88d4e4c4aa8144cc47c798af4abdf031f923090edd9f2c671a740147f2299972226d8da831b1bf9292d50b9d041002914b83b8773567242bc1fe9f13dc9b50d1eabae57ef14a32b64f680ec1afbb557e997537bc691f4b48daf149c6bc122bc98c40457022451eee417e90e6bb27214d6e48a5eb4f42c0f6d4fc7fa25d5298267e089f01438f781ce1737c91fb1ff2bb5eb03c48d19165f8c14330a9f416ec2025fb2c7a90099abe1191d59477214c45db7c2695bf42ba7a68003ba62d3f4309804291446901fec0a01bc6ec8d30381d5b19ac4523b048c1419b2d62463a979d9f3f5d551e189efc6da11f91c145babe60def39c4f33e448dd8218b86997906fd97147c9fc92ccb55bf22165def99885dfef9b30db8d7141cd8c5a21d1ebdfcb8e7adeae001aaf49d398d711428ad0eda5e50e7b1c513cf061c844d4c2de7387d147a5e4482abc0246b0fdf49daa6d752b44743c4c91439729107456821f547d72fb2fe21f9058f748e62146ee3c3f0d52b23a528bf58e186146c683d8e8cf414ae2590abf9493e078f847b4086c0f860c6e7f0951482085a4bdc636cbc676bf8d9a5c6481714a547271488254c9ee996df157fcfd747174df7f68468dd631406c05fe1816b37ff863a53619c1e57cca3bf3b5214ce80368247b82d11a754a2424043bd7ae8822b34140d53e2e838eec006d6d977b84b0f2dc5b187764b1416c37ce881ed900ff132f69bc44c0e13bc4a68f7142acd7c9a80f832e91c9d4259fb4f9d4fea139b9214e328c2c3e589c092150183e3263552ff6659986d14b32a32702b33b7ab5d2a81bed787e4339847e75f14fd687626ffaac7ac3cc53e9f0d281857795a1d88140332d320ca1edb982b3f1522563f0d6a1cca0eec1496f69b08b6abec5d04519bb4896ec629614c13a4148dfda787c29b5b412aa52b5ee5783080d3d53e0814b75b099fd26b77ae243f0a395dd4fecc4d16ab7414ca196f92a27df89db6bc5aa02dcb82c7d562c61614bb01aff4d1d7ab4c2315d9a5a7e8222d6c5c021714bf38a0fd15bfcab1ed7871134a41a635a70f1bf7148efa112ff21b6d77047771a99235bed2f0bc2f1d14db2e88a142808fcd6f54f1aa8fd155e5504dc6af142e1cd3ef5b53df51619c943789ab9f04402be084145eea5e8d76317c6d7f0413f0335673dc57181bef146d024279a40c78e3737eb4f0a4bdc36f535ece0314be5f56a2fb7249cc96cad4163e292cfaca325aa414d5a050b30bf4039b2ceccce256d1f65cce57b92f14c00fbd362963ba8926fd979bcb342af78e51274f14e783d4fe677f4cb1320a2c53c9db587a697f5a5714dfcfa328b19066e4dff6371c221eaeecd5b2ae4e14b59a6725c815273784f719e1f53c463e37f4a2f9148c028c96ea7e63651b26dd49c0f4297689b26f8f14f5d6558a8a0a1cd9d13ad848af0f9f81f60d2a8614b22639b0b462e1349475d775e24456ff6866b2ce14c30d61c989f201d6adef1388451c482b5cb41075146c754627ee286910b6ff3cffdb2474ce80c887a8142b79eb3dacd19531b939e9ab74d32fd2b960f1ab1447978767c566a16f3c30c8e91c55cae7785dddd714ac04293384a1a6d9358f26d7fcdd7f5ec506e7d7140da456b225f093e8e6afa88c9907306b889a5d2f14a17b240123a105f76ac068bb98e1c1d0b5a5480b14a3f886968d3af75efa65c4af6b92c00169f46204144df613f8484ae360c58c62f3f2566a539ea58acf14e52ee032ceb813311db5519b6268c5fffbad0c2f14b19dfb57c7091669810a2804b19c9294cc5ba78e14045c5f336656fabf381afb381f3bdfeb7a43d8c41430339c219cdd16bb9ab8d27d2d922f6cea5a47201472218ebb5685bf70144e6078a354aa1edab9039714d5e7494af02f0ef94da72faff281b2f338bc7c9a1475972306cb76a472a7a9ccf6d23d02d725e940b61449c4cb85c71d66eb1ce45694fae35a038ccf222114d9447ffac8da9eeea47cba6e21fd871223f5f04514c700491d1a638e47e757f06f7134fcc0e62c1645144ade817e18c7c4c3cb08bf2b696934a3f0c792de14b4ebe29a6f4726c62fd19ed23b11734ff5d9152f143bc4fc5fd4b8e67137915babcd7b27b905ace39114ef90d7f8cb7ed91977d74eff0ce7a696bc8acaa414e8b3a47ea04a4ffa7dfee599c43fdeb1a0c08386141521cac51070eaa325b0b492d8bac6929543d7a814e210d70362fa6369f35a67d8de9d5fcc5677efc21432dae324cf64302ac4df1b134e9f35a189eea4cb14ca67d72de6553d725315f117f930ee1d5acc0c1814ead9f0747b62d2f3a6b0de4c5d09bfae51b50e15140eb0c56652322e46c66fcb74d58b9309f2651f5914065667d9cffca0c9944360f7ba5ea4638348412214ac21d95db50216bbdb1ce1c9318988d3f3b9058514d992705748a228eca9228a1ab4df2e43eceac1f614fc9c095eff0acf17f5bdd8ed2408509e5490216414aa8b4e5b22761b3494de7e5697af482de92932cf14d48bc89d36f5b6061a97fe38a90544e5ad7f7ca614a28f79dbb15e2d25baf020832b562276bba2ac5614e0422c4c4130469cfe77e7730bf68dbc088758dc141bc0db576fdfbd61fd32a05f2e341255a8ede33414e90302ce9772b4bd99146a90575d18881641580414c15394a735f20fedd9622fd0149a1ac049b31749145e820ca35fa8fa295f91b0b545b2ea42d495c2e8146402e226a97534d08acd710d95c69e1781b53ca414c6f4634cd0c90e92824b7f6e182e88a29275e628140b6dd1b7113ed17fc84e7290403c9ca165ef5b020163797a016579a98801627a7a01667aa6880165797a016779a98801647a51937a01687aa6880167797a016979a98801667a52937a016a7aa6880169797a016b79a98801687a53937a016c7aa688016b797a016d79a988016a7a54937a016e7aa688016d7a7a016e79a98801707a7a017179a98801737a7a017479a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201378878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21029f89741ca3f8a7593919e4f47d907ddb3ff125a2df22b1803295c346e1a2773aac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : pparse script = some (lock.prefixOps.map POp.norm, lock.rest.norm) := by
  decide +kernel

theorem valid : lock.Valid := by unfold PinLock.Valid; decide +kernel

/-- Every commitment has 20 bytes: contract 4 makes it no number and contract 5 no key. -/
theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.k = 5 ∧ lock.gates.length = 8 ∧ lock.pool.length = 99 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contracts 4 and 5, every function `rip` for `OP_RIPEMD160`, and the first three contracts as
every statement about a script: for each position an index, the gate's items and, at the first 5,
a tag, and a last item; the indexes run `pinRun` on the 99 commitments in the order of the
stack, each position taking the hash of its opening and each pinned one the `rip` of its tag; these
13 entries with some rest are a rearrangement of the pool; every gate's four checks hold and
`T` has exactly the gate's length; the last item verifies under the key; the 9 script codes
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

end PinLevel85

end Gate
