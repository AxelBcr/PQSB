/-
PinLevel93: the P2WSH lock with pins, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 93 of `qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit 36660a8, built by
`script_of(coms, pub, limits, k)` from the public test label 'p2wsh pins check'. Its
secrets follow from that label: a test lock, never to be funded.

2,402 bytes, 8 gates that ask [54, 59, 59, 59, 59, 59, 59, 59] bytes, 99 commitments, pins at the first 5
positions, no clamp, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser of `PinsBytes.lean` on these bytes (`decide +kernel`, no axiom). `sound` is
`pin_bytes_chain` for them.
-/
import GateProof.PinsBytes

namespace Gate

namespace PinLevel93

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
    h "73d53b8bb821455e0e06d2c7150ade3202775b3a",
    h "a720581012917464140b82237ebd4e9aaae78bd0",
    h "fd43fb05e398dc50521df55680493e19fe94bc16",
    h "b18585937e7fd77bf521dca84c8f4aa100b56399",
    h "652197283c7acd82dea529d979ad343830fc99a9",
    h "86b7ab01dc9abf218e172e5a801a4a34465997be",
    h "bef1cbef0b5bbfa2b43d6a0892ff4418bddb3401",
    h "4167bfaccb2ea6c3541d8b620e9f6130e7e54292",
    h "380b0fc0f8c019fc075cbcec5891bd43c68f4b2a",
    h "57d678b6f4540519d6eaea07aeab6cc654942ce8",
    h "a9df12b87bea5d135cb3b8f1a63a815abecbb935",
    h "ca8b4a6db1db56871997db2bea1c0475b02a1d43",
    h "593472b0b4dc21c1cb84002a013bd94640f87077",
    h "1e4162e7c38e2025024b2c4426e347b385a2ff25",
    h "6098cf7e66864699dc4ef511141f54aa72e83314",
    h "b921da139d84b0bd9b13b1165155c8c9e952bcee",
    h "2e1fea50aab5901a580071b58049681a55896cbc",
    h "0194ea96b8211845400a49b7247fabf42a289468",
    h "84ff220867772704cb530e666d0e32399ee0206c",
    h "c617da56fbcbc7875964fcd4111cea82e654a2e6",
    h "7e10aff7972ea412d3a738607ea4191e5879d913",
    h "97a8db61bf177bab011f1aec6f27352fd9ade254",
    h "14d3cb2e8c525a607af85e971be52d295de13fd0",
    h "d69a3ae4596855aa1a025b6e2ff1438206119a61",
    h "112eca506895213a850f39e72d9268ab69c5a9a9",
    h "11b326c3a646f1c2e925ed384a305314994d25bb",
    h "7254c9af2e6d60508459f5bb55c344153cff1600",
    h "295f6a1f6cf831a58ea651c47c207ea21734e782",
    h "5cccba08f0d95177580c36afe582d7d1de84b4cb",
    h "40e8ae385e926057424e5944d4967c1707e8af0a",
    h "8195e50b25715082467cdbe216cd1eebe6d8c6df",
    h "035dcdefaaa6d8d1c1bc2e3baa92be58edb63502",
    h "1b2cf3ac82e89d27bc5edbe6f56dbfd23b985966",
    h "8c6ccb817e11f7893264718105db2c2b6165c707",
    h "c4546d476196fb03cab13e5f18903ccf92adf91c",
    h "3df4748b7efd3a6d762b6c12fc4932149b09612e",
    h "4a8fa75fc4250fbb3211147bc15fb9d955d2ac64",
    h "a662dca3c27487aba7843074f23412db1be4b7cc",
    h "969597dd3608b70e772093ecc2d7f58a11cfd7ac",
    h "953024e31ee44abc231cad5b0a17f2eeccb793f2",
    h "7aeb4eefef824b593f8baad08dd46e026494ead1",
    h "9b128c1332e25f33a1b7af6b0bfa156aa7c833a2",
    h "17e49fd60ef055c5c6cb35e73766e6777993f07d",
    h "442c804470c14859974bbe9b13fef8f8ed2aa279",
    h "e172eee9aeca40d0d30ceb04661cf44e09a154b6",
    h "dd8bb0aa5c732327bd6cba1571e9c4291e0d74cb",
    h "c5634f83089eb45c835de174c5da7c44ccb9bfed",
    h "afdf29b534a91eda4461057097f85669197ef934",
    h "9b298a99e7126ef5fdbd7d5058016776de15f2f3",
    h "f6586520c0392cbdd492f9e0e44b854c8bf9075b",
    h "4a40ee96ad61ddf54b4b34b61d7e8c74ad4f416c",
    h "7d370ebd459106a3eab9c63796c3f0e9e3f77785",
    h "0a8f2e54720b4f73885d94a5c918551e4ebec257",
    h "9281b1595065d9c51838416c3412e518076b344f",
    h "f3b15c1679d536baf0bcd835319a8eba27a2f99f",
    h "204e1aa804c5670a84a032820eba2903d7a87fe3",
    h "262dbb5116fcc31f88d55e9d98ca81c81a625f27",
    h "b8b16480a8eda5b613a97db908c5eaca551f29c7",
    h "90709a40ff50762552e726c444e784588c5adbf1",
    h "83e8b1bc462713eaccb8f2655677a957e84cecf5",
    h "d633ae4e949ce870bf384d9081efd82350321980",
    h "cb40745b1d87ef323b615ea0de6645c39e4cc2c2",
    h "673e4389b445168a073576a659bbd06245c98416",
    h "93516d6605882e5f111f4add86c51dc8fb1850ec",
    h "4429db5a08c4cc75502d1bd12a5cd32fce26c0b2",
    h "70ef4528c99a44c9c704ea59034656f9b1c87e51",
    h "c0dd07a6efa078b90aca4977e5cecc9f4288dda0",
    h "aef8290b4a11be6f42752081b1a4e431303402ba",
    h "3cffae5d0a92ccde395fdf46237515e960ee4436",
    h "cd1b0f56b76cde36bb72837dcc3f923b8759e497",
    h "2092d0f3071145b4d7746da74088b6e7d2ccc4c4",
    h "1e0f507dad62f6cc9314e6cbde97bc61474434d3",
    h "f412793a487b5dd6e95c83d1023b5b9436d50fcc",
    h "37e3d3f1092e2ae9d16d50fca4d5b59fd6fa1483",
    h "92cc5f4091d2011acc2ad448f8c8e6c97bc9b5a6",
    h "a6ee2ee0787b48c4f9ab25747b3d41aa4fc8963f",
    h "3bf6d17e5fa3fd0ce9a695cd9cadbf584cc12516",
    h "73f9565c2e3d5809626e132697941f9e045058cf",
    h "e3356c9bda0a145cb91dd13579aea9ff43d024b6",
    h "fe61e50a777024747071db4c8f0d887bd9509bf2",
    h "f3bad9d5725beab2694fdd8af253ca2c34e65627",
    h "5f63c1dc814f0538b20eec26de6f72cb0d6927ff",
    h "e3d021526ab32ad28c0adc2756c2979a4e97fb20",
    h "e5e80abc9c4b98850417be8d3e833ace8407d928",
    h "0ce87a40241ad91e797c8e441fe6b3df44a73863",
    h "b2431b42cabdbb393c28ae1a8c741a9600e7f88d",
    h "c06e24ae91a42db0fdb9822ef8b1058d0fbc3e7b",
    h "652c7530c74c91f31238d528af6a48a4d8256158",
    h "08c4aa57c55ecd6a2ad27b0ab6ca6cf5fb1230e9",
    h "80d5088016c1b708516203757e1e34e68f30b78a",
    h "45473a6714d3f9a4241335522c7a28943808eedd",
    h "6c5f54172ca1d243d2f0009a5d0245649e3be1b7",
    h "48e003be93b7f3c7e129d95f36c16227c59ef225",
    h "bd32e6c2053606822eafad7877e9608e1b887028",
    h "3fb90ac775f22d9d54e8a4eb4d4a986fa20227dd",
    h "b87ad0c159681b1fe5dcf48b8808377f3f7660fd",
    h "8fcc6c3d99271b359c276a1bea925ac8c3e0cfa9",
    h "0c88bfa4bcb4da1c9a796891f49e6d77a32eb92e",
    h "40017d96046fc8b3f69f3a7c8189f11cce11fa17"]
  k := 5
  gates := [⟨false, 54⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "03f6c0f5f4278208799e8503088b290bf898da0326821288ab37a3d699a61c47c0"

/-- The bytes of the script. -/
def script : Bytes := h "1473d53b8bb821455e0e06d2c7150ade3202775b3a14a720581012917464140b82237ebd4e9aaae78bd014fd43fb05e398dc50521df55680493e19fe94bc1614b18585937e7fd77bf521dca84c8f4aa100b5639914652197283c7acd82dea529d979ad343830fc99a91486b7ab01dc9abf218e172e5a801a4a34465997be14bef1cbef0b5bbfa2b43d6a0892ff4418bddb3401144167bfaccb2ea6c3541d8b620e9f6130e7e5429214380b0fc0f8c019fc075cbcec5891bd43c68f4b2a1457d678b6f4540519d6eaea07aeab6cc654942ce814a9df12b87bea5d135cb3b8f1a63a815abecbb93514ca8b4a6db1db56871997db2bea1c0475b02a1d4314593472b0b4dc21c1cb84002a013bd94640f87077141e4162e7c38e2025024b2c4426e347b385a2ff25146098cf7e66864699dc4ef511141f54aa72e8331414b921da139d84b0bd9b13b1165155c8c9e952bcee142e1fea50aab5901a580071b58049681a55896cbc140194ea96b8211845400a49b7247fabf42a2894681484ff220867772704cb530e666d0e32399ee0206c14c617da56fbcbc7875964fcd4111cea82e654a2e6147e10aff7972ea412d3a738607ea4191e5879d9131497a8db61bf177bab011f1aec6f27352fd9ade2541414d3cb2e8c525a607af85e971be52d295de13fd014d69a3ae4596855aa1a025b6e2ff1438206119a6114112eca506895213a850f39e72d9268ab69c5a9a91411b326c3a646f1c2e925ed384a305314994d25bb147254c9af2e6d60508459f5bb55c344153cff160014295f6a1f6cf831a58ea651c47c207ea21734e782145cccba08f0d95177580c36afe582d7d1de84b4cb1440e8ae385e926057424e5944d4967c1707e8af0a148195e50b25715082467cdbe216cd1eebe6d8c6df14035dcdefaaa6d8d1c1bc2e3baa92be58edb63502141b2cf3ac82e89d27bc5edbe6f56dbfd23b985966148c6ccb817e11f7893264718105db2c2b6165c70714c4546d476196fb03cab13e5f18903ccf92adf91c143df4748b7efd3a6d762b6c12fc4932149b09612e144a8fa75fc4250fbb3211147bc15fb9d955d2ac6414a662dca3c27487aba7843074f23412db1be4b7cc14969597dd3608b70e772093ecc2d7f58a11cfd7ac14953024e31ee44abc231cad5b0a17f2eeccb793f2147aeb4eefef824b593f8baad08dd46e026494ead1149b128c1332e25f33a1b7af6b0bfa156aa7c833a21417e49fd60ef055c5c6cb35e73766e6777993f07d14442c804470c14859974bbe9b13fef8f8ed2aa27914e172eee9aeca40d0d30ceb04661cf44e09a154b614dd8bb0aa5c732327bd6cba1571e9c4291e0d74cb14c5634f83089eb45c835de174c5da7c44ccb9bfed14afdf29b534a91eda4461057097f85669197ef934149b298a99e7126ef5fdbd7d5058016776de15f2f314f6586520c0392cbdd492f9e0e44b854c8bf9075b144a40ee96ad61ddf54b4b34b61d7e8c74ad4f416c147d370ebd459106a3eab9c63796c3f0e9e3f77785140a8f2e54720b4f73885d94a5c918551e4ebec257149281b1595065d9c51838416c3412e518076b344f14f3b15c1679d536baf0bcd835319a8eba27a2f99f14204e1aa804c5670a84a032820eba2903d7a87fe314262dbb5116fcc31f88d55e9d98ca81c81a625f2714b8b16480a8eda5b613a97db908c5eaca551f29c71490709a40ff50762552e726c444e784588c5adbf11483e8b1bc462713eaccb8f2655677a957e84cecf514d633ae4e949ce870bf384d9081efd8235032198014cb40745b1d87ef323b615ea0de6645c39e4cc2c214673e4389b445168a073576a659bbd06245c984161493516d6605882e5f111f4add86c51dc8fb1850ec144429db5a08c4cc75502d1bd12a5cd32fce26c0b21470ef4528c99a44c9c704ea59034656f9b1c87e5114c0dd07a6efa078b90aca4977e5cecc9f4288dda014aef8290b4a11be6f42752081b1a4e431303402ba143cffae5d0a92ccde395fdf46237515e960ee443614cd1b0f56b76cde36bb72837dcc3f923b8759e497142092d0f3071145b4d7746da74088b6e7d2ccc4c4141e0f507dad62f6cc9314e6cbde97bc61474434d314f412793a487b5dd6e95c83d1023b5b9436d50fcc1437e3d3f1092e2ae9d16d50fca4d5b59fd6fa14831492cc5f4091d2011acc2ad448f8c8e6c97bc9b5a614a6ee2ee0787b48c4f9ab25747b3d41aa4fc8963f143bf6d17e5fa3fd0ce9a695cd9cadbf584cc125161473f9565c2e3d5809626e132697941f9e045058cf14e3356c9bda0a145cb91dd13579aea9ff43d024b614fe61e50a777024747071db4c8f0d887bd9509bf214f3bad9d5725beab2694fdd8af253ca2c34e65627145f63c1dc814f0538b20eec26de6f72cb0d6927ff14e3d021526ab32ad28c0adc2756c2979a4e97fb2014e5e80abc9c4b98850417be8d3e833ace8407d928140ce87a40241ad91e797c8e441fe6b3df44a7386314b2431b42cabdbb393c28ae1a8c741a9600e7f88d14c06e24ae91a42db0fdb9822ef8b1058d0fbc3e7b14652c7530c74c91f31238d528af6a48a4d82561581408c4aa57c55ecd6a2ad27b0ab6ca6cf5fb1230e91480d5088016c1b708516203757e1e34e68f30b78a1445473a6714d3f9a4241335522c7a28943808eedd146c5f54172ca1d243d2f0009a5d0245649e3be1b71448e003be93b7f3c7e129d95f36c16227c59ef22514bd32e6c2053606822eafad7877e9608e1b887028143fb90ac775f22d9d54e8a4eb4d4a986fa20227dd14b87ad0c159681b1fe5dcf48b8808377f3f7660fd148fcc6c3d99271b359c276a1bea925ac8c3e0cfa9140c88bfa4bcb4da1c9a796891f49e6d77a32eb92e1440017d96046fc8b3f69f3a7c8189f11cce11fa170163797a016579a98801627a7a01667aa6880165797a016779a98801647a51937a01687aa6880167797a016979a98801667a52937a016a7aa6880169797a016b79a98801687a53937a016c7aa688016b797a016d79a988016a7a54937a016e7aa688016d7a7a016e79a98801707a7a017179a98801737a7a017479a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201368878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2103f6c0f5f4278208799e8503088b290bf898da0326821288ab37a3d699a61c47c0ac"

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

end PinLevel93

end Gate
