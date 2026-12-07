/-
TagFirstLevel96: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 96 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 1 arrangement.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,686 bytes, schedule `AllBlCllllf` with joins `422`, 8 positions that ask [54, 59, 59, 59, 59, 59, 59, 59] bytes,
113 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstLevel96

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
    h "549ae7aa2dd2213004598696cc64499662431e3f",
    h "40941263a87fa276e417e071d071adbb28ec9b0e",
    h "03232263d670fd8d3a607a6b6c03202f97243895",
    h "422ed039b2d280b9ca36a95a3218856ed9855b88",
    h "bec6019d3d48e0a2f1315375cd242cacb4ee2eaa",
    h "3aa8c0e2503ee6ad6cfa82ff2514fe8e71be19b4",
    h "c5ed3cb5b6b84689a28639927a48f95e154982eb",
    h "87dc08819985f3dd913368a9e774e7a5d718c3f8",
    h "6a182af097af44fbd67d30bd87bb3df414144918",
    h "7e9edf1fa92d1639318dd381f43dac7882f232c2",
    h "297db3831afae9b9c706c50bad92a26d3dbff9bf",
    h "aec44423e04c9a83a28b476925ac4d1b35bea0b3",
    h "3f86f2d32890b90180454e1894dab7f713baaea0",
    h "2cc27ec9edecde35789cb5a3adc30dcf9a8fc0bc",
    h "f6435dbda8ae48b45735be89d146e3abc903dad0",
    h "7dfc64a9e188d781106a65b65fb55e72271234a9",
    h "318480888007fbceeecec8dd08f1976950050ab8",
    h "7f79020a28372d3dbd5568558d16c9af35cf8408",
    h "bc4a25076dfc2d684545de563e611bb3c953c8e0",
    h "54a2ef9b081f07aeb57224e1bedf96e84ce7c5ec",
    h "7a7dc797f37d3006bde4fe197c41222883a22604",
    h "e4ceb7e10980605159d05d6a64a543442c461d32",
    h "5d6052ad3f94fc80db86265128d9e33f8b323ce1",
    h "03d60af338779b9f37f985ae7136be405ea7f94a",
    h "4bce535e13271647e71e3088b7b48a298926fa15",
    h "d8235b2d6b4c36b019b32f6e68eb77f82a1a3773",
    h "ce81f3147b2c6945dbe4ef21e2bf4f87971caf18",
    h "825ec792fbf37805105c4aaf3330dae7727b03da",
    h "c4ba1e60441f6fe6c20afb71583e0b9f1c7c4613",
    h "081e2168c097908e0c48340eab868e070f6dc2bc",
    h "27623d43e8c7ee9659f57daa40f5bd4373fedc96",
    h "843d7c263e9839d4b8fe918e7d8f45f049a9a4ac",
    h "942ee3cacdba0338dc2d85d9007e22fd02d8e7ba",
    h "eadec153d4792fc258144f08b22b5f690ba65c19",
    h "55f4a5fc1186169a0ba4b0beb776359bb5dd30a5",
    h "5a5f15f758cff95cbde2c155329e3336d765d060",
    h "92d3bc0a37031e1afe09d22d35224d1b5d0d26f6",
    h "bd0e6c4fccb3cc3c41b931710235e4c47ba9fa5a",
    h "324a57c6d972a6ea1c03d80af623699d294b30e0",
    h "b02bbf6be455638544f77f8b9d19be7833d67dd2",
    h "9ae62bf0ec987a58b06e67bbd1d97d7843515412",
    h "63164c66847b923f3af93d56b4a21051a3177776",
    h "d09c2282dd9da99d6075940d6dfc1c7b984db204",
    h "4444e4236dbb0debe5f93c04f3ef23e9fe6e646c",
    h "c3a0e9708fad0745875fa6070b7b0b6013667ee5",
    h "39501a8bfe634a38bbd74825180ecc7e94c08d13",
    h "04f92540b22986e58351211664a57d847d630195",
    h "9e4007dad91767500e84668dd50354b7d9fa02d2",
    h "c2d7eb2010573348234a4b5728642c94715c95f7",
    h "4bc556b8de075a37cf0e467e38ebd8bff09b7b6b",
    h "d04f8920091faa36ee503e25e6b2162661fcb410",
    h "fc5b8fc87cbb6d76551fe053636107a84bf6f728",
    h "7a078004ba9e540e9e14b29c596a99a2a4b4c2de",
    h "c3a93c6a2ac7eb87d1b53f87eab51e84d4a77e92",
    h "fc3427fbe668fd6c9d04f7c2b6e79383c7be085b",
    h "93db28b872fa5ffcfd94ce220e6f09ab5615d459",
    h "11624a8896e2592be469eacd282c7ded2f47634d",
    h "93c86375798f97e71e627b4429d07651f52c4b1c",
    h "02dd654f1e32bd6f8df3c1b78581e3a43408f290",
    h "addaec3668458cc58a3e833b9878f3c42469df32",
    h "1891a609bb0804656af6f389704ab96d49df26f1",
    h "623ac107c2cab23044ad2880083ebe7c39b1e8f6",
    h "16069faaa51a2fa616173b1d1eac906b50e403d4",
    h "3c69063e2a03e015d985c0078cc7b015ff989e69",
    h "84064411ece4422a6ae04a573c196f111ad07c9c",
    h "a015b3b17b6e184e2f96100746494142295f4a17",
    h "27d47fe830ba2838a002fe5544f14491d76a8ab9",
    h "9341f532c698d05304df3bbc0d3c8e21b1d05e7d",
    h "6bcbf006fc7ec3d35a033ab7a224cca1a0ffd4dd",
    h "4b461ecf40a1c085c947a9d7d787f751e77e51d0",
    h "4ec999933f89c860b827f5989c349d14349ad9a8",
    h "c5fdf7e0574a4e50aaf5799a2f707feb3c6523cc",
    h "9cc19ea3c559b033a5546342443da11a3f7d0331",
    h "31f9df791286b5d7424c4db77c6c5c8bab55c01e",
    h "8df3c2f414fd8e0b46245a6a52211987a69726b7",
    h "1acf725df6b754ac684ce42db8906607bd2278b1",
    h "ce93c6fa24c3f67c7a7156e906ad1a3d0a42030d",
    h "5a57ac62b199608d4c9b6945c12a6d553dfcc8f0",
    h "ff7631b2c97f08887e519b8f6c6c6b1df9aedbae",
    h "992567ab78a11555711a632a0ed1a0a50e872614",
    h "fa4adeefd772aa300387241777903a83c9dca4ae",
    h "6c9de50cf1adb1cd30f49aad7241eb687211f4fd",
    h "5c7e6ac92f6698792a616baaa2318ff003bb84ae",
    h "45d9a04b890055cdb865088d666e620f1d3eb28c",
    h "de7f8e0689be69053d1bee123576f7e2d43b8eb9",
    h "acb6321c2f94b811b54137a5e444a383de8fbfa9",
    h "b6db03d59bb2f815a5ae407c6aadc982ae19d131",
    h "d6b76fbe121d3912d1964ed26da551bc04e7b7de",
    h "9836cf985bbbc9c347fd5eca402e4f35de203457",
    h "7e9d9e91e0bc84bbc1201c898d4c49503dadccf1",
    h "65be31e89076bb89a633bab3de9151e3f589c304",
    h "0b62dd4493169f7f1342afd756bc91713106ac1d",
    h "5220334200e2272c16c59b63047abe7a9927b44f",
    h "bd98b69f0982175994b113c52cd769cd5fa71006",
    h "c6ae3eea7b1d055a3c9bb0fa583b9002bc9e1176",
    h "2b784a615e561e818817a45750b0aa34128461af",
    h "f236e21c77e6c2ed11ec123d7a2393d69a5dac6c",
    h "3dac02ae1a88521fd356aea538c4409f40b5b17e",
    h "c33f219ec99b097236713202e3bc7c6aadec3b7b",
    h "2450efc55a1e5e801268c5ac8042284649d5e93c",
    h "b6d1afb1338a9e192360d8bb474b833a563b28e7",
    h "3e3ab38f4a05f5089048b0dc2ce475f82a87e6b1",
    h "935dee77b02d092f5b7f74e851714db4d394e2fa",
    h "d45978065250d63b2a54b2c13b60b9f1bf92e4d9",
    h "9f5637e38ba44b3383cfb0d5da3e74d7634b9b04",
    h "65759a8c9ff917c42655e0289beb8bf959350c4c",
    h "f2364568f8255a0a4620c0ef571a71f0b619b08d",
    h "78cd6e20115e902700b99863988157e75e10fce0",
    h "b5ed7a71110e9d867c271d63ace26ab6f3456085",
    h "261f9586fef07beaeef390a2f90368be7a9dc600",
    h "c3456898462b5cc58b1b88790d61b5db1f67cfba",
    h "8ff10d0f22f50e01199555c2ee2818a69675bf19",
    h "4ba432e32f5ffc781bc0f47f98c78f3a3773d6b6"]
  ngroups := 3
  evs := [.grp 0 4 [6, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [5, 2], .look 1 1 2, .grp 2 2 [4, 3], .look 2 1 3, .look 2 0 4, .look 1 0 5, .look 0 0 6, .free 7]
  gates := [⟨false, 54⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "02ad13020ed3abb397773a8a596ccbe3853a49b34e61108593806ed528a41957cf"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14549ae7aa2dd2213004598696cc64499662431e3f1440941263a87fa276e417e071d071adbb28ec9b0e1403232263d670fd8d3a607a6b6c03202f9724389514422ed039b2d280b9ca36a95a3218856ed9855b8814bec6019d3d48e0a2f1315375cd242cacb4ee2eaa143aa8c0e2503ee6ad6cfa82ff2514fe8e71be19b414c5ed3cb5b6b84689a28639927a48f95e154982eb1487dc08819985f3dd913368a9e774e7a5d718c3f8146a182af097af44fbd67d30bd87bb3df414144918147e9edf1fa92d1639318dd381f43dac7882f232c214297db3831afae9b9c706c50bad92a26d3dbff9bf14aec44423e04c9a83a28b476925ac4d1b35bea0b3143f86f2d32890b90180454e1894dab7f713baaea0142cc27ec9edecde35789cb5a3adc30dcf9a8fc0bc14f6435dbda8ae48b45735be89d146e3abc903dad0147dfc64a9e188d781106a65b65fb55e72271234a914318480888007fbceeecec8dd08f1976950050ab8147f79020a28372d3dbd5568558d16c9af35cf840814bc4a25076dfc2d684545de563e611bb3c953c8e01454a2ef9b081f07aeb57224e1bedf96e84ce7c5ec147a7dc797f37d3006bde4fe197c41222883a2260414e4ceb7e10980605159d05d6a64a543442c461d32145d6052ad3f94fc80db86265128d9e33f8b323ce11403d60af338779b9f37f985ae7136be405ea7f94a144bce535e13271647e71e3088b7b48a298926fa1514d8235b2d6b4c36b019b32f6e68eb77f82a1a377314ce81f3147b2c6945dbe4ef21e2bf4f87971caf1814825ec792fbf37805105c4aaf3330dae7727b03da14c4ba1e60441f6fe6c20afb71583e0b9f1c7c461314081e2168c097908e0c48340eab868e070f6dc2bc1427623d43e8c7ee9659f57daa40f5bd4373fedc9614843d7c263e9839d4b8fe918e7d8f45f049a9a4ac14942ee3cacdba0338dc2d85d9007e22fd02d8e7ba14eadec153d4792fc258144f08b22b5f690ba65c191455f4a5fc1186169a0ba4b0beb776359bb5dd30a5145a5f15f758cff95cbde2c155329e3336d765d0601492d3bc0a37031e1afe09d22d35224d1b5d0d26f614bd0e6c4fccb3cc3c41b931710235e4c47ba9fa5a14324a57c6d972a6ea1c03d80af623699d294b30e014b02bbf6be455638544f77f8b9d19be7833d67dd2149ae62bf0ec987a58b06e67bbd1d97d78435154121463164c66847b923f3af93d56b4a21051a317777614d09c2282dd9da99d6075940d6dfc1c7b984db204144444e4236dbb0debe5f93c04f3ef23e9fe6e646c14c3a0e9708fad0745875fa6070b7b0b6013667ee51439501a8bfe634a38bbd74825180ecc7e94c08d131404f92540b22986e58351211664a57d847d630195149e4007dad91767500e84668dd50354b7d9fa02d214c2d7eb2010573348234a4b5728642c94715c95f7144bc556b8de075a37cf0e467e38ebd8bff09b7b6b14d04f8920091faa36ee503e25e6b2162661fcb41014fc5b8fc87cbb6d76551fe053636107a84bf6f728147a078004ba9e540e9e14b29c596a99a2a4b4c2de14c3a93c6a2ac7eb87d1b53f87eab51e84d4a77e9214fc3427fbe668fd6c9d04f7c2b6e79383c7be085b1493db28b872fa5ffcfd94ce220e6f09ab5615d4591411624a8896e2592be469eacd282c7ded2f47634d1493c86375798f97e71e627b4429d07651f52c4b1c1402dd654f1e32bd6f8df3c1b78581e3a43408f29014addaec3668458cc58a3e833b9878f3c42469df32141891a609bb0804656af6f389704ab96d49df26f114623ac107c2cab23044ad2880083ebe7c39b1e8f61416069faaa51a2fa616173b1d1eac906b50e403d4143c69063e2a03e015d985c0078cc7b015ff989e691484064411ece4422a6ae04a573c196f111ad07c9c14a015b3b17b6e184e2f96100746494142295f4a171427d47fe830ba2838a002fe5544f14491d76a8ab9149341f532c698d05304df3bbc0d3c8e21b1d05e7d146bcbf006fc7ec3d35a033ab7a224cca1a0ffd4dd144b461ecf40a1c085c947a9d7d787f751e77e51d0144ec999933f89c860b827f5989c349d14349ad9a814c5fdf7e0574a4e50aaf5799a2f707feb3c6523cc149cc19ea3c559b033a5546342443da11a3f7d03311431f9df791286b5d7424c4db77c6c5c8bab55c01e148df3c2f414fd8e0b46245a6a52211987a69726b7141acf725df6b754ac684ce42db8906607bd2278b114ce93c6fa24c3f67c7a7156e906ad1a3d0a42030d145a57ac62b199608d4c9b6945c12a6d553dfcc8f014ff7631b2c97f08887e519b8f6c6c6b1df9aedbae14992567ab78a11555711a632a0ed1a0a50e87261414fa4adeefd772aa300387241777903a83c9dca4ae146c9de50cf1adb1cd30f49aad7241eb687211f4fd145c7e6ac92f6698792a616baaa2318ff003bb84ae1445d9a04b890055cdb865088d666e620f1d3eb28c14de7f8e0689be69053d1bee123576f7e2d43b8eb914acb6321c2f94b811b54137a5e444a383de8fbfa914b6db03d59bb2f815a5ae407c6aadc982ae19d13114d6b76fbe121d3912d1964ed26da551bc04e7b7de149836cf985bbbc9c347fd5eca402e4f35de203457147e9d9e91e0bc84bbc1201c898d4c49503dadccf11465be31e89076bb89a633bab3de9151e3f589c304140b62dd4493169f7f1342afd756bc91713106ac1d145220334200e2272c16c59b63047abe7a9927b44f14bd98b69f0982175994b113c52cd769cd5fa7100614c6ae3eea7b1d055a3c9bb0fa583b9002bc9e1176142b784a615e561e818817a45750b0aa34128461af14f236e21c77e6c2ed11ec123d7a2393d69a5dac6c143dac02ae1a88521fd356aea538c4409f40b5b17e14c33f219ec99b097236713202e3bc7c6aadec3b7b142450efc55a1e5e801268c5ac8042284649d5e93c14b6d1afb1338a9e192360d8bb474b833a563b28e7143e3ab38f4a05f5089048b0dc2ce475f82a87e6b114935dee77b02d092f5b7f74e851714db4d394e2fa14d45978065250d63b2a54b2c13b60b9f1bf92e4d9149f5637e38ba44b3383cfb0d5da3e74d7634b9b041465759a8c9ff917c42655e0289beb8bf959350c4c14f2364568f8255a0a4620c0ef571a71f0b619b08d1478cd6e20115e902700b99863988157e75e10fce014b5ed7a71110e9d867c271d63ace26ab6f345608514261f9586fef07beaeef390a2f90368be7a9dc60014c3456898462b5cc58b1b88790d61b5db1f67cfba148ff10d0f22f50e01199555c2ee2818a69675bf19144ba432e32f5ffc781bc0f47f98c78f3a3773d6b6028f007a01777a01737a6f94947a029b007aa6887a017379a9887a017579a9880286007a01787a6e94907a0295007aa6887a017879a988017f7a017b7a6e94907a0291007aa6887a017b79a9887a017d79a9887a017f79a9887a02810079a9880283007a7a02840079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201368878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2102ad13020ed3abb397773a8a596ccbe3853a49b34e61108593806ed528a41957cfac"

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

end TagFirstLevel96

end Gate
