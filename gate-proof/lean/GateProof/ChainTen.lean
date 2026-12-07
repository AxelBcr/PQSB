/-
ChainTen: a gate lock without banks, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

"chain ten" of `multisig/research/scripts/gate_pool_lock.py` at its target, built from the public
test label 'chain lock check'. Its secrets follow from that label: a test lock, never to be funded.

2,165 bytes, 10 gates that ask [58, 58, 58, 58, 59, 59, 59, 59, 59, 59] bytes, 88 commitments,
the clamp at the last pick only, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser on these bytes (`decide +kernel`, no axiom). `sound` is `cpool_bytes_chain` or
`cpool_bytes_sound` of `ChainScript.lean` for them.
-/
import GateProof.ChainScript

namespace Gate

namespace ChainTen

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the bytes. -/
def lock : CPoolLock where
  pool := [
    h "5a48482b391b27684408156a84e89d175848e19f",
    h "a88d39c6be2afe757b74c3bec3910203991f9ff4",
    h "c1200ae533a29f2f096d9bffa1f87dc7bb350c64",
    h "cbdd03c72921bcc416ec670198bf202818883f3f",
    h "d870f8888f87e8e91e0e4cb0602af91a638756b0",
    h "f8aa0b27035950c4c97e75222012ee3616262148",
    h "e38bf4721c866b6958184fb97ae99f3ebe9e528f",
    h "d144cfa4674ebf93b647f834aa7bb4eb27c42328",
    h "c086ca74ff1981d4e47dfc01184bc8d3a2237aeb",
    h "8c43e37f715c73a06e61f89eb23ddf654ad68fba",
    h "1771d6128f9db31a950fbc7a7bbafdde3db8ff53",
    h "2e0289a0d2d7073ef2ee5baf0907c9b6e66a8666",
    h "e2b57d9c9df72527033352eb76e6130c55ea9369",
    h "77ec5142f3ad57c7f3f2b0ecca280047174c4bfb",
    h "2cad45b00916b9ed91eccdf889190c2f448b8c1f",
    h "fa7819ee243239859c6967b6270bc560334e0209",
    h "d8d5378e8d8e6f15339202009dfdb275406b4562",
    h "89bd3f23ab748915929c3f1b84385cd259a0540c",
    h "d660ac6d7f68b09cd75cbb69916c40a860fc2b17",
    h "a025aa6b2c931aaa7552fa95f683b2179c2626d8",
    h "fd1589153806d72cc8147eb164ab215dd9010b01",
    h "1880767fd786e2bc35132cf100341ad2cf835fbf",
    h "0285a186f5d00c82d9295e09268cb1567117282c",
    h "c2985b7d2d4b54b904145882a481909ec17e02f4",
    h "26723f967b9bae994a200d989e56977e391cacaf",
    h "8e1e7123ae85440bf1732fcccddfcebc74768ee0",
    h "748861b96602c1c60f0e0602ddd67f989d801290",
    h "69e23b53bb8bf78156142ab74e9bdf97cba541c6",
    h "a93d31c15beab9834ac09bb11f053102b735aa79",
    h "63515d1f39506fda258b904cd16f28995037a687",
    h "2bb26079d1470929cad10d52aeefa3e9bcfa9039",
    h "9967ce64d561e0304213ac302768b0888d32802d",
    h "1e8f227761b51300ea0790a8723fa80183f0862e",
    h "ef24a8c5de48c43f01d3d1f82c0c4948f1e54043",
    h "6ed405f9882382b0be1755b1ecf663d599b5587b",
    h "bd4363e3f135bf5eb0d62c55728af60f457f6262",
    h "b753a354aff210b522dfe24cc8cff5e2f8a3c177",
    h "466069a87f463319c75a696a9c78fb7192f3d8be",
    h "9a3338968e268e5a4f9528e16dbf081fa8622c73",
    h "3828e23dd09cd3cf9576150f128c89758bbf04f9",
    h "833b04ab4a00f08ea0894294b05d254b0438c076",
    h "e355eb81b6b70455982358cfbb5c0d7c4b857057",
    h "d383ad5b4052078f27a9916d22e1a4e9f5372d1b",
    h "c9fb9e06a4af8106694556f1a639598ec63f241c",
    h "0b9ce0bcc21c289fa11ab9253f96169bb14e9ba2",
    h "3aa6412d4030196ae18d8c17be94d077880c1273",
    h "3301252ffeab5334c8b5bdf7d5643b77c58a0f21",
    h "47af373b4da365211f1ad6cab339b178ec094105",
    h "7cbd6c19cb3baa3cd97130b92c8030afe662c260",
    h "402097e794c707a758fcfe4338df28d3343abca6",
    h "bba573d573c56eabed176eb80500470f56766b91",
    h "c4f37f6936e29138c4f0a097ae358754a32ffd6a",
    h "1eb756d8eebca9af346d3de29b9018d9d5d0643c",
    h "1056e6f7b2208058fdfeec29e620a2fdb88d69cb",
    h "1626e3e2fb90879741d207b843a79ff6df0ab5ef",
    h "db145bfe6233cca26b4f8e4479aacac754b99fab",
    h "d65538ca7af6a036bf43ec985a73bd3008a59078",
    h "dcd9e861701fcf9f1c4a4804e725e66243da4994",
    h "d8c5f9d9091ba25596724cedf144e3f4de69ff94",
    h "29955bb5e95d9e0e4216dcdbfe5b5e4e50e3d0e2",
    h "a8536ab8204ecf385be363bbeafdd24266f19e40",
    h "0b090cf8f4eaa663bfdaca61f525326f06fc18a6",
    h "8c0e0d1bb3c1a75b7ae244999966a1a37ef833af",
    h "7fea2bb3c9eab53d2f72d581b4d306c272cce23c",
    h "9617dad319a3b09b1e71d97584456750b80524fb",
    h "7250ee1864164728be41a3cbf2b74dd91cd21f1a",
    h "1c128d035a5d35ac7d454f17bb65339f175eed9e",
    h "b68baa6518d514f2d75435ef0cbc25e2f0c22b02",
    h "0e34688c9b193e8718867f55228a3f7be2296383",
    h "19f63ee657b21eeb0fcf4f1e221a69bb967f01b2",
    h "6f98ec7275471d41a722711710fa85f617d8b40f",
    h "8f6a2b27e0bb7825edd7634b4285812a99849101",
    h "16a48025814e0d960df1c28c3d032f5a9d53b053",
    h "42d2af9263836cc7c5972dca205b20db955abcb7",
    h "371a06eb66515f35e3757f87f2c6c73e02c5fbc0",
    h "7151a9c0a00035609d1408424955357689b5db24",
    h "915c7dcd2fa89f97907e487cb27d74e199d0e63f",
    h "e8089acd7715b386e165a066d45d777a2976ccb6",
    h "1be13e97f0f7b6729b0b367c266a3fedeb0a5e51",
    h "3648ff0972c7223f60728882c2ee51145664bddf",
    h "58187e5485661b2c0a36abd39461d4f25afb80f7",
    h "0ce6e3c79052573252a5cc02ade167efc27a948c",
    h "20318aa6898ba236e7daf542ef201b55e7809ac3",
    h "70c17431711d78c8df23affefa095bc399d6e1d9",
    h "1b055a15a2a2e2621da11049885fa96b1c9794f7",
    h "b26cd018956e1e9b3f0dc88812768325e0c5031d",
    h "04323bbc0b6653deee45eb925698b88fa43af7b0",
    h "1130d81c261d6a12e5e4279cc83c76c473c16d45"]
  fewClamps := true
  gates := [⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "036f0aec5a104c7cbbaa3d5b76a6da131da6ddf05a25c0675f513497d5601452e7"

/-- The bytes of the script. -/
def script : Bytes := h "145a48482b391b27684408156a84e89d175848e19f14a88d39c6be2afe757b74c3bec3910203991f9ff414c1200ae533a29f2f096d9bffa1f87dc7bb350c6414cbdd03c72921bcc416ec670198bf202818883f3f14d870f8888f87e8e91e0e4cb0602af91a638756b014f8aa0b27035950c4c97e75222012ee361626214814e38bf4721c866b6958184fb97ae99f3ebe9e528f14d144cfa4674ebf93b647f834aa7bb4eb27c4232814c086ca74ff1981d4e47dfc01184bc8d3a2237aeb148c43e37f715c73a06e61f89eb23ddf654ad68fba141771d6128f9db31a950fbc7a7bbafdde3db8ff53142e0289a0d2d7073ef2ee5baf0907c9b6e66a866614e2b57d9c9df72527033352eb76e6130c55ea93691477ec5142f3ad57c7f3f2b0ecca280047174c4bfb142cad45b00916b9ed91eccdf889190c2f448b8c1f14fa7819ee243239859c6967b6270bc560334e020914d8d5378e8d8e6f15339202009dfdb275406b45621489bd3f23ab748915929c3f1b84385cd259a0540c14d660ac6d7f68b09cd75cbb69916c40a860fc2b1714a025aa6b2c931aaa7552fa95f683b2179c2626d814fd1589153806d72cc8147eb164ab215dd9010b01141880767fd786e2bc35132cf100341ad2cf835fbf140285a186f5d00c82d9295e09268cb1567117282c14c2985b7d2d4b54b904145882a481909ec17e02f41426723f967b9bae994a200d989e56977e391cacaf148e1e7123ae85440bf1732fcccddfcebc74768ee014748861b96602c1c60f0e0602ddd67f989d8012901469e23b53bb8bf78156142ab74e9bdf97cba541c614a93d31c15beab9834ac09bb11f053102b735aa791463515d1f39506fda258b904cd16f28995037a687142bb26079d1470929cad10d52aeefa3e9bcfa9039149967ce64d561e0304213ac302768b0888d32802d141e8f227761b51300ea0790a8723fa80183f0862e14ef24a8c5de48c43f01d3d1f82c0c4948f1e54043146ed405f9882382b0be1755b1ecf663d599b5587b14bd4363e3f135bf5eb0d62c55728af60f457f626214b753a354aff210b522dfe24cc8cff5e2f8a3c17714466069a87f463319c75a696a9c78fb7192f3d8be149a3338968e268e5a4f9528e16dbf081fa8622c73143828e23dd09cd3cf9576150f128c89758bbf04f914833b04ab4a00f08ea0894294b05d254b0438c07614e355eb81b6b70455982358cfbb5c0d7c4b85705714d383ad5b4052078f27a9916d22e1a4e9f5372d1b14c9fb9e06a4af8106694556f1a639598ec63f241c140b9ce0bcc21c289fa11ab9253f96169bb14e9ba2143aa6412d4030196ae18d8c17be94d077880c1273143301252ffeab5334c8b5bdf7d5643b77c58a0f211447af373b4da365211f1ad6cab339b178ec094105147cbd6c19cb3baa3cd97130b92c8030afe662c26014402097e794c707a758fcfe4338df28d3343abca614bba573d573c56eabed176eb80500470f56766b9114c4f37f6936e29138c4f0a097ae358754a32ffd6a141eb756d8eebca9af346d3de29b9018d9d5d0643c141056e6f7b2208058fdfeec29e620a2fdb88d69cb141626e3e2fb90879741d207b843a79ff6df0ab5ef14db145bfe6233cca26b4f8e4479aacac754b99fab14d65538ca7af6a036bf43ec985a73bd3008a5907814dcd9e861701fcf9f1c4a4804e725e66243da499414d8c5f9d9091ba25596724cedf144e3f4de69ff941429955bb5e95d9e0e4216dcdbfe5b5e4e50e3d0e214a8536ab8204ecf385be363bbeafdd24266f19e40140b090cf8f4eaa663bfdaca61f525326f06fc18a6148c0e0d1bb3c1a75b7ae244999966a1a37ef833af147fea2bb3c9eab53d2f72d581b4d306c272cce23c149617dad319a3b09b1e71d97584456750b80524fb147250ee1864164728be41a3cbf2b74dd91cd21f1a141c128d035a5d35ac7d454f17bb65339f175eed9e14b68baa6518d514f2d75435ef0cbc25e2f0c22b02140e34688c9b193e8718867f55228a3f7be22963831419f63ee657b21eeb0fcf4f1e221a69bb967f01b2146f98ec7275471d41a722711710fa85f617d8b40f148f6a2b27e0bb7825edd7634b4285812a998491011416a48025814e0d960df1c28c3d032f5a9d53b0531442d2af9263836cc7c5972dca205b20db955abcb714371a06eb66515f35e3757f87f2c6c73e02c5fbc0147151a9c0a00035609d1408424955357689b5db2414915c7dcd2fa89f97907e487cb27d74e199d0e63f14e8089acd7715b386e165a066d45d777a2976ccb6141be13e97f0f7b6729b0b367c266a3fedeb0a5e51143648ff0972c7223f60728882c2ee51145664bddf1458187e5485661b2c0a36abd39461d4f25afb80f7140ce6e3c79052573252a5cc02ade167efc27a948c1420318aa6898ba236e7daf542ef201b55e7809ac31470c17431711d78c8df23affefa095bc399d6e1d9141b055a15a2a2e2621da11049885fa96b1c9794f714b26cd018956e1e9b3f0dc88812768325e0c5031d1404323bbc0b6653deee45eb925698b88fa43af7b0141130d81c261d6a12e5e4279cc83c76c473c16d4501587a7a016279a98801577a7a016479a98801567a7a016679a98801557a7a016879a98801547a7a016a79a98801537a7a016c79a98801527a7a016e79a98801517a7a017079a98801507a7a017279a988014f7a014ea37a017479a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21036f0aec5a104c7cbbaa3d5b76a6da131da6ddf05a25c0675f513497d5601452e7ac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : parse script = some lock.prog.norm := by decide +kernel

theorem valid : lock.Valid := by unfold CPoolLock.Valid; decide +kernel

/-- Every commitment has more than four bytes, so contract 4 makes it no number. -/
theorem long : ∀ c ∈ lock.pool, 4 < c.length := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.fewClamps = true ∧ lock.gates.length = 10 ∧ lock.pool.length = 88 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contract 4, and the first three contracts as every statement about a script: an index for each
gate, the gates' items and a last item; the openings' hashes with some rest are a rearrangement of
the 88 commitments, so no index named an item under the pool; every gate's four checks hold
and `T` has exactly the gate's length; the last item verifies under the key; the 11 script
codes are pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {n : ℕ} [Fact n.Prime] {Ty : Type} (E : Env n Ty) (hnumb : NumberBytes E)
    (hlong : LongNumberContract E) (w : List Bytes) (hacc : BytesAccept E script w) :
    ∃ idx left rs last sepEnd, w = idx ++ (flat rs ++ [last]) ∧
      idx.length = lock.gates.length ∧ ((rs.map fun r => E.hash160 r.H) ++ left).Perm lock.pool ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  cpool_bytes_chain E hnumb hlong lock script parse_eq valid long chain w hacc

end ChainTen

end Gate
