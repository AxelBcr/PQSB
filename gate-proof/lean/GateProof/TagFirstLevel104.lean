/-
TagFirstLevel104: the candidate with tags over groups, checked first, interleaved, given as its bytes. Written by
`gate-proof/check/tagfirst_instance.py` from the builder; do not edit by hand.

The row of target 104 of `research/tagfirst/levels/levels.json` on the branch `tagfirst-levels` of
veilgets/test-pqsb-stuff, with the published spend leaving at most 1 arrangement.
Built by `ilock.script_of` through `irun.ILock` (research/tagfirst/ilock.py of commit 33dbd7b with this repository's qsb2, the files of tagfirst-import (5de2bce), read from pqai-btc-everything/implementation-app) from the public test label 'tagfirst check'.
Its secrets follow from that label: a test lock, never to be funded.

2,686 bytes, schedule `AllBlCllllf` with joins `422`, 8 positions that ask [53, 59, 59, 59, 59, 59, 59, 59] bytes,
113 commitments, 3 groups. The events are those of `ilock.events`.

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the parser of
`TagFirstBytes.lean` on these bytes (`decide +kernel`, no axiom). `ok` is what `tlock_sound` asks of the schedule,
also by the kernel. `sound` is `tag_bytes_chain` for them.
-/
import GateProof.TagFirstCases

namespace Gate

namespace TagFirstLevel104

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
    h "c440fcfb021bfe18ec54afe38ee0e9c691e01ae2",
    h "ba8b8d363a24ae13746267a9674c511bb3ea14c0",
    h "7f949789a93f338a6df3c6572fe65a516b7df258",
    h "c082d4dbdba2e2d1fc52ac2ce2ef2c69bb4961f6",
    h "57dd8e01a636a29c7a71b538c4595524b9a30983",
    h "7538aebddf1b37cbabf7e41b19e3a9447f022fef",
    h "418d2ab4e21c3a3d4c3790aaeeb3e3ae946cdc0a",
    h "e9ba7df1aeba266a38efbfd5e1b8b81b4057cd54",
    h "83fb5f773c1c7048c76bdc59f015769dafd9362d",
    h "4f9bb164781757e231149215f90f88fdc36b7773",
    h "a7abad0bbacaa8b622b6ff8f818433c618e4b15f",
    h "dee1c4144c60b082bec725ba62cb0ac2317799b8",
    h "7ea2b3117e10ed34514b4014f0e45e664117e526",
    h "d41750038d1d32b54d80abb610d7bada8677d157",
    h "ba5638b2e10108b19d7296899ed06e712016d222",
    h "8853cfc6de93657cd47512e74c47dfa95a9a8946",
    h "fc85304fdb9bace8eb01a37e4cfc99f60281057d",
    h "1eba5ba7b22ad7f31fc8a359241ab4a108ec6400",
    h "c303dc0c2888999528a21ed2dff72965734fa381",
    h "7fc047443c08f06ad9edd7b044e0fe97342c4a1f",
    h "5d3adaeb28fa14639fc6deff5b751e44eb50443a",
    h "842c91216940455e80d80991ba1e489a4089dcab",
    h "96cd5e66fd82eb0bec9c34353e77f616b5d3d58a",
    h "6bd7e0c5bd591995deb9b860bdd04a6182397311",
    h "8fcbb1f78c4d0712e43657b8a88b2d0b3a28eb61",
    h "c0d656191e95f58293fc652591366484a06080b8",
    h "07f7eee576fdf41ee57d654643344b86626ea71c",
    h "f358d1af3af5b3503bc310dd429c0a17e7633f7a",
    h "5d76b3e958edf4f1b6388559d3ff45a7468e5976",
    h "1385f670bd2976b951bb6a36b81ed3b4c29c669a",
    h "9f814beea3945edec5bebab6aff26fefb57487b4",
    h "43f858f806f4dfcc64f1f7ca8e778f010b01f675",
    h "c91bbd6e5f34ca8f9d7e3e06cf08d9a31b0d8365",
    h "2cf8db47f79f4bf4b0475c80dbd858173bd07662",
    h "84fdcefd50891e07887d8fe6cc8b589d3f1a18aa",
    h "320276615117a488a5da1ce0149f04225f3561c0",
    h "abb22db1400508f15c92a587d54a955284101bd7",
    h "0eb56fef8f8515ac4844089216196480a22ec6e0",
    h "8db98fa46bc985d3d2c20c74843e7e51228e8896",
    h "01d0f31173b48550ced71e5b712b40333130e87d",
    h "9fd54f6c8abd5b72dc46b16eb1a12fb8f6964b18",
    h "2433e0ccb670229301b665d8e2d64caa91f205bb",
    h "c2ba53359cc83a2246575153849f6dc8862a5a93",
    h "77c52cc362838f2d89d16772031c50103b6d05e5",
    h "6bb2fe0d8cb447f1c25f6ef1553c3a6cd9bc0ba6",
    h "e7f462a0ee9a26298b43bdde6dfb0e74b2156ba2",
    h "a2ccfc4992bb1517493f279e5cab26776d9f4444",
    h "1c1d1832dc501bcb2074bd556d2d9fb24dd1e864",
    h "961dcb94d28616e1ac6a6cb51e42a02284409d4d",
    h "a903a087792516debf9e658edf8f27dfe72ddab1",
    h "d446ced6fd0c591e189f77012ed1c3b8d81fe4a0",
    h "ea534b19a97d4e2cf9178c6bf9b2a5ff560a9888",
    h "228f70ad2520932a7036c8882875f82ed99a9dc1",
    h "d2e887c11a186f8a9b7e521b973daaa5a9e573e7",
    h "6dddae83b62dff8bba4410558277dd650aba4acc",
    h "573671fcbbb622b31f840b432076aa9cea00270e",
    h "e6bb57ff7e57ed656dcd788f635d957b41ab007a",
    h "2bf26e129e3b519f0e10e5aa174873b2c409eb6f",
    h "5bd8ad9edc96cc6f3f5ae9f80a687f55a93ce17a",
    h "a9a97d924a8b24f16d9399724a1106651ad7b25f",
    h "0f511a0c8bc30017192df95884f1f97b97471701",
    h "6d2793ce4379db20cd049e90d5d4d0106a9667e3",
    h "44c30bb96a066a97e7b35bfd084682bfad8d51b8",
    h "663408d744228de1ae7d8403667703df43f3ac78",
    h "4232314de2f9ad3e4ecd652c2d4ad86ae55c380c",
    h "8417b5ee27713414d90584ac713ecd895c691a66",
    h "ac638c33154baf66d5a504106e65ec3696272dd5",
    h "1239f5b879c930779958d9e1b8de796a80dcf76f",
    h "cb37607940acfb258986263627796b0c9024cf58",
    h "632f671732b20aa3eda53cfa6f1eae872b6f84a6",
    h "8560bd9ee594e8b9dc31bfc90dc897b98fa0cf9a",
    h "bdf701961d76c66f615b80215ea12e284b83a9a3",
    h "1472d2233262e843f1affe7db7cd3de2c316a86f",
    h "8a08ba3b579ca5958a439f336d7446af43b5adb0",
    h "209fcbfeedfff94c89fa3f1268f0ab9c23d4fcc0",
    h "8aabd33201b8efc3290110778ca9314677b587df",
    h "0831b7cf11e88a68ad92a7fbafeb49d282986464",
    h "8579332b46b49e93b65e25a24c2bfa411e1bf073",
    h "76ccf81cf5df54972282409a4d1cd7c0148b76e2",
    h "1530a42d5cefbc7e27b8a52dfd11e6c599a118aa",
    h "04f29cf32b1f0c82942ec25f12e180e906170e5c",
    h "ce6878adb1396a24bc7ed2d71a3a16df9e3601ad",
    h "65c4fe811eaa64db7cd0a801633e319177ac7523",
    h "8fe0a3654ab4767e747ecd05a8ae60cf5569b0f3",
    h "0dd103b92d5413a6a51b7295efdf2f46e357c28c",
    h "ad603e3b871c46f3e73980d02307280f9c9082c0",
    h "68eb1d41bba0ceeef7dc0b66cbe74dccab07268d",
    h "cf8d02e4ab61e85e015c62e70a10d5d3ff902fc7",
    h "8f837a84c4e48f9ca7f6e0e1a3dc4c6e64d97234",
    h "9162fd0d4cbcfb11c6c530ad0d4d3a85d5e4dbbe",
    h "48c51dfb4aeb282776507cfeeb3d8a5bdda08a8a",
    h "25798e6004a8016bccd082705d68aefe8885439c",
    h "f6d5c3ceb94d00e139c50059841675cd696e94cd",
    h "a761388d8e699d29d9ca4e6079a2c20ad61a1446",
    h "4be7ee60c69d577db65fa1be011669c26c10cd46",
    h "7deee6d8e3a6fa9db85e8cad6ec6b45a3fad45d3",
    h "7c83f5b1e2dbc26cf222d327479b6e38d711069f",
    h "92e58bafae867cea81e6b8203a88e8c780c10a5b",
    h "abff095b6702da7b7260786d0667e96d599837e4",
    h "13363330f7573c4039eb18eddf17f1fb266179ea",
    h "d63654d1b27a4072b5ba379920ca1b7f52dbb915",
    h "6b1867c74f746b9f67b0904f451bbf0c89d5fd25",
    h "64cb059ed2c0aeab7b6749261e869fb354a7907e",
    h "2a56e4aca6afc3cb9374990953316a0cfef4c940",
    h "83eb593dd9abdf6ea219514bc6975d0206c519ae",
    h "686ddc8534b378a356c38cb65179ab7f2589c648",
    h "78a9019607513dad2b70ed60c522809c4a1cbc14",
    h "327ddd5e4f4a0bb0fcff67c6817b24e329e13e85",
    h "6913944f5b0150fc0ba2cbb7c0d46d237ab40df1",
    h "bb38dfd7d1978a261604cbc7e3b3be74cccdddc7",
    h "2f21de6eb624dd16ffae105e1b6f4bd04847786f",
    h "7fd98e4c5d1ebe7d7da38ece0f4c199ab06070e6",
    h "072fa3703044e1a7a720c6264788478934196105"]
  ngroups := 3
  evs := [.grp 0 4 [6, 1, 0], .look 0 2 0, .look 0 1 1, .grp 1 2 [5, 2], .look 1 1 2, .grp 2 2 [4, 3], .look 2 1 3, .look 2 0 4, .look 1 0 5, .look 0 0 6, .free 7]
  gates := [⟨false, 53⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "033c6b0bbd8710699fe99cc04c68199a7b9edc4de61edf01b8004854420a871a5c"

/-- The bytes of the script, as `ilock.script_of` builds them. -/
def script : Bytes := h "14c440fcfb021bfe18ec54afe38ee0e9c691e01ae214ba8b8d363a24ae13746267a9674c511bb3ea14c0147f949789a93f338a6df3c6572fe65a516b7df25814c082d4dbdba2e2d1fc52ac2ce2ef2c69bb4961f61457dd8e01a636a29c7a71b538c4595524b9a30983147538aebddf1b37cbabf7e41b19e3a9447f022fef14418d2ab4e21c3a3d4c3790aaeeb3e3ae946cdc0a14e9ba7df1aeba266a38efbfd5e1b8b81b4057cd541483fb5f773c1c7048c76bdc59f015769dafd9362d144f9bb164781757e231149215f90f88fdc36b777314a7abad0bbacaa8b622b6ff8f818433c618e4b15f14dee1c4144c60b082bec725ba62cb0ac2317799b8147ea2b3117e10ed34514b4014f0e45e664117e52614d41750038d1d32b54d80abb610d7bada8677d15714ba5638b2e10108b19d7296899ed06e712016d222148853cfc6de93657cd47512e74c47dfa95a9a894614fc85304fdb9bace8eb01a37e4cfc99f60281057d141eba5ba7b22ad7f31fc8a359241ab4a108ec640014c303dc0c2888999528a21ed2dff72965734fa381147fc047443c08f06ad9edd7b044e0fe97342c4a1f145d3adaeb28fa14639fc6deff5b751e44eb50443a14842c91216940455e80d80991ba1e489a4089dcab1496cd5e66fd82eb0bec9c34353e77f616b5d3d58a146bd7e0c5bd591995deb9b860bdd04a6182397311148fcbb1f78c4d0712e43657b8a88b2d0b3a28eb6114c0d656191e95f58293fc652591366484a06080b81407f7eee576fdf41ee57d654643344b86626ea71c14f358d1af3af5b3503bc310dd429c0a17e7633f7a145d76b3e958edf4f1b6388559d3ff45a7468e5976141385f670bd2976b951bb6a36b81ed3b4c29c669a149f814beea3945edec5bebab6aff26fefb57487b41443f858f806f4dfcc64f1f7ca8e778f010b01f67514c91bbd6e5f34ca8f9d7e3e06cf08d9a31b0d8365142cf8db47f79f4bf4b0475c80dbd858173bd076621484fdcefd50891e07887d8fe6cc8b589d3f1a18aa14320276615117a488a5da1ce0149f04225f3561c014abb22db1400508f15c92a587d54a955284101bd7140eb56fef8f8515ac4844089216196480a22ec6e0148db98fa46bc985d3d2c20c74843e7e51228e88961401d0f31173b48550ced71e5b712b40333130e87d149fd54f6c8abd5b72dc46b16eb1a12fb8f6964b18142433e0ccb670229301b665d8e2d64caa91f205bb14c2ba53359cc83a2246575153849f6dc8862a5a931477c52cc362838f2d89d16772031c50103b6d05e5146bb2fe0d8cb447f1c25f6ef1553c3a6cd9bc0ba614e7f462a0ee9a26298b43bdde6dfb0e74b2156ba214a2ccfc4992bb1517493f279e5cab26776d9f4444141c1d1832dc501bcb2074bd556d2d9fb24dd1e86414961dcb94d28616e1ac6a6cb51e42a02284409d4d14a903a087792516debf9e658edf8f27dfe72ddab114d446ced6fd0c591e189f77012ed1c3b8d81fe4a014ea534b19a97d4e2cf9178c6bf9b2a5ff560a988814228f70ad2520932a7036c8882875f82ed99a9dc114d2e887c11a186f8a9b7e521b973daaa5a9e573e7146dddae83b62dff8bba4410558277dd650aba4acc14573671fcbbb622b31f840b432076aa9cea00270e14e6bb57ff7e57ed656dcd788f635d957b41ab007a142bf26e129e3b519f0e10e5aa174873b2c409eb6f145bd8ad9edc96cc6f3f5ae9f80a687f55a93ce17a14a9a97d924a8b24f16d9399724a1106651ad7b25f140f511a0c8bc30017192df95884f1f97b97471701146d2793ce4379db20cd049e90d5d4d0106a9667e31444c30bb96a066a97e7b35bfd084682bfad8d51b814663408d744228de1ae7d8403667703df43f3ac78144232314de2f9ad3e4ecd652c2d4ad86ae55c380c148417b5ee27713414d90584ac713ecd895c691a6614ac638c33154baf66d5a504106e65ec3696272dd5141239f5b879c930779958d9e1b8de796a80dcf76f14cb37607940acfb258986263627796b0c9024cf5814632f671732b20aa3eda53cfa6f1eae872b6f84a6148560bd9ee594e8b9dc31bfc90dc897b98fa0cf9a14bdf701961d76c66f615b80215ea12e284b83a9a3141472d2233262e843f1affe7db7cd3de2c316a86f148a08ba3b579ca5958a439f336d7446af43b5adb014209fcbfeedfff94c89fa3f1268f0ab9c23d4fcc0148aabd33201b8efc3290110778ca9314677b587df140831b7cf11e88a68ad92a7fbafeb49d282986464148579332b46b49e93b65e25a24c2bfa411e1bf0731476ccf81cf5df54972282409a4d1cd7c0148b76e2141530a42d5cefbc7e27b8a52dfd11e6c599a118aa1404f29cf32b1f0c82942ec25f12e180e906170e5c14ce6878adb1396a24bc7ed2d71a3a16df9e3601ad1465c4fe811eaa64db7cd0a801633e319177ac7523148fe0a3654ab4767e747ecd05a8ae60cf5569b0f3140dd103b92d5413a6a51b7295efdf2f46e357c28c14ad603e3b871c46f3e73980d02307280f9c9082c01468eb1d41bba0ceeef7dc0b66cbe74dccab07268d14cf8d02e4ab61e85e015c62e70a10d5d3ff902fc7148f837a84c4e48f9ca7f6e0e1a3dc4c6e64d97234149162fd0d4cbcfb11c6c530ad0d4d3a85d5e4dbbe1448c51dfb4aeb282776507cfeeb3d8a5bdda08a8a1425798e6004a8016bccd082705d68aefe8885439c14f6d5c3ceb94d00e139c50059841675cd696e94cd14a761388d8e699d29d9ca4e6079a2c20ad61a1446144be7ee60c69d577db65fa1be011669c26c10cd46147deee6d8e3a6fa9db85e8cad6ec6b45a3fad45d3147c83f5b1e2dbc26cf222d327479b6e38d711069f1492e58bafae867cea81e6b8203a88e8c780c10a5b14abff095b6702da7b7260786d0667e96d599837e41413363330f7573c4039eb18eddf17f1fb266179ea14d63654d1b27a4072b5ba379920ca1b7f52dbb915146b1867c74f746b9f67b0904f451bbf0c89d5fd251464cb059ed2c0aeab7b6749261e869fb354a7907e142a56e4aca6afc3cb9374990953316a0cfef4c9401483eb593dd9abdf6ea219514bc6975d0206c519ae14686ddc8534b378a356c38cb65179ab7f2589c6481478a9019607513dad2b70ed60c522809c4a1cbc1414327ddd5e4f4a0bb0fcff67c6817b24e329e13e85146913944f5b0150fc0ba2cbb7c0d46d237ab40df114bb38dfd7d1978a261604cbc7e3b3be74cccdddc7142f21de6eb624dd16ffae105e1b6f4bd04847786f147fd98e4c5d1ebe7d7da38ece0f4c199ab06070e614072fa3703044e1a7a720c6264788478934196105028f007a01777a01737a6f94947a029b007aa6887a017379a9887a017579a9880286007a01787a6e94907a0295007aa6887a017879a988017f7a017b7a6e94907a0291007aa6887a017b79a9887a017d79a9887a017f79a9887a02810079a9880283007a7a02840079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201358878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21033c6b0bbd8710699fe99cc04c68199a7b9edc4de61edf01b8004854420a871a5cac"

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

end TagFirstLevel104

end Gate
