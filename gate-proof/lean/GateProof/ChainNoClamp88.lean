/-
ChainNoClamp88: the P2WSH lock without a clamp, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 88 of `qsb2/p2wsh.py`, branch `pqai-btc-main` at commit 44d80c3, built by
`script_of(coms, pub, limits, clamp=False)` from the public test label 'p2wsh no clamp check'. Its
secrets follow from that label: a test lock, never to be funded.

2,205 bytes, 10 gates that ask [57, 58, 58, 58, 59, 59, 59, 59, 59, 59] bytes, 90 commitments, no clamp, each index next to
its gate's items, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser on these bytes (`decide +kernel`, no axiom). `sound` is `npool_bytes_chain` of
`NoClamp.lean` for them.
-/
import GateProof.NoClamp

namespace Gate

namespace ChainNoClamp88

/-- A hex digit, lower case. -/
def hd (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

/-- Bytes from hex digits, two at a time. -/
def hx : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (hd a * 16 + hd b) :: hx rest
  | _ => []

def h (s : String) : Bytes := hx s.toList

/-- The lock, as read from the bytes. -/
def lock : NPoolLock where
  pool := [
    h "15d1d3a59f5fc852d0ff202cb707a298d7f228f7",
    h "bcb53878f764cb0d64b86f674b2a308e9f78f1e8",
    h "fc3ce899f855c95c4675bb4ea27cb577f85457ac",
    h "19aa10b1e73923017b92ee783230af9cb0c0fb2d",
    h "2c71921b5f6a57302971e8dd1458e46a20e791d7",
    h "705dbb4ac6069f571d6cbb610b30fee14c6eb844",
    h "ec5cda2e473ce58a210e40c41ab0d1558f734e5a",
    h "2a6351a2d23dad463144a4ade2a4c08350b606aa",
    h "3bf652633e9478cc7657072cfe0f88a9ae0c56d3",
    h "d02f15e20ba191a96e2d5019749ec8fdd1dadc7f",
    h "9e73797e6b1afda7bf8ab48f1556a36abcf155b8",
    h "57f3b621a1ce2905862210ad504f505864efbc59",
    h "10ffb03a92f03c478be60e68d22b3a13e0c35ad8",
    h "af63639db184e17c27390e2a3cc1b83c4db78f08",
    h "4f2bb4c3553b06dd310ea16d1e11522cd0fddfef",
    h "3767127f78aa92345edec5fab7b30e0342250b84",
    h "cde03ae45149f2b882dbd1e8f227eb61f193067a",
    h "e71fe512ce2cab88e4de0dd6fdc822daf8acc2c2",
    h "c2fbee8d3a91a0637bd5f24ad9ec4db5fc302430",
    h "ec01ecbfff4ce61c7d21f424b7b8c227c9c83c7c",
    h "d013b53e3c4dbfad2685b45d5d97b8c2d88ea7cd",
    h "a57c28063c5ce9cbf8e34c28613c113c84e8865e",
    h "f1ff72679dccab59312b5a1021e6c2d969cf4bc7",
    h "c7d34350a7bb12d65d299ee3be60193c39fc1e26",
    h "7b237381da4153b6ab53aae512f29c2727ed828b",
    h "9f55f42deac29eb922f8706f498efe547e1cd168",
    h "63645fe4934617044f65798795d1c7884c280cf3",
    h "f0d61922471e353fd9723cc933b454f93fa5f18c",
    h "a29a48e966a05e71d33e11c904e605440f1ed131",
    h "2e2930793e3db8d2bc4f5640e9ffb908db74338a",
    h "401a427e7bd78c090237f2c6408c4113972781cd",
    h "f14ba525dd27874b58944cebf1a733543232aa0c",
    h "320b8dacd2fd193e5f07c75c14315434d18f0067",
    h "61483ee5dff2d971ac17abf009fafdec77ecc4b4",
    h "37de6fd5307a2bdbe2b7e19955f16d9c5c2ac73c",
    h "9d1c1fca90a4a9aa6ee5933e3186d68ac850be91",
    h "b9b6845510b63f4fad48d003bf693a989f77ff99",
    h "24a6548d3a5fe95610323c40945fa07b7a4c7559",
    h "18e067d03f26f40fdbca990ddfddcb7df4603619",
    h "27592c48c5337e39cae3d78464e658d2b61fd00e",
    h "999b8d8c3d78aac548fa6d91a1b3c6f22900766e",
    h "f206981d6241088952ef3340bfe399cdeeba7419",
    h "d342e37505f2a70a4ab3614543c14bcf7e8720cc",
    h "b7c01b3f845e30aeb80a03461a0b77de4d2129d3",
    h "dfd96026cba2b0c9de7423c526e090dd1a4ac8ba",
    h "20c55827f6a747aa1ba0d486f7e15d7631864f29",
    h "e2d7b46127b55d21bcc5e383cde3f35d0a1de701",
    h "c48794354bd24e711277652857d371b4d04e1344",
    h "e8d57c6232819f99554f06e4f42db68628c8454f",
    h "2212631ba5b7ba7a0d14ec31def20af048ff596c",
    h "1fcb20b24dbe865b88a0b54736e4a4c109533f7c",
    h "b32875ebe808e869717835e8159cfa5353a48309",
    h "4dfd4df1ef90614eedb22d3615cc8a2691c8dd7f",
    h "91a09dc960827c46bb212cf7f04e6a2c4455cd7d",
    h "cdd6d4b797f1c1878e9a4adbf827c1a085642f80",
    h "b026033d1fc7c04837fa41eb8b4c3ed592c8053c",
    h "3e299a4958b0c83edd6afa9d587c96236543b163",
    h "b3abdfd84331ed00e0cd56d0b82bb4aef586f2d1",
    h "ca9a704b05c946ea0a6b9ce24d7eceef7e453b7d",
    h "87244b74cd500beec79bfc93d03b7da3bb139d88",
    h "8a0450e6527539e1ed81eb586fb5dce1811ad25a",
    h "b3540a5ccb592df8ffde6fe87c68d3e8a9343b25",
    h "e11553a84b33a2363b0d1e8a4bd32fefe6e60896",
    h "34e1d3121040bdfb0481b43e3845f1f375bc18db",
    h "510a12959479984abd8651ad14353f39df2dfedf",
    h "dfc604761dd232088838a20568846bf8ecc99b83",
    h "cc0dbe575f32abc127090a7d11f7271e3c33a5d2",
    h "acff8495d57346ce682a758b4de6667bde5c23d0",
    h "e7d4b67bbc08ed74285b056e81fc2ef647ffd7f9",
    h "f7e76f64215375c3e3f8ed8111488aca57aacae8",
    h "e844fbe15062e266019caa47dc06dcc6e7a533de",
    h "b45cd603ec5488b10c303412006611fef917a989",
    h "fc566568f076dae883485ee9f6f204d61d56709c",
    h "865ab8aa7fed2331009b975990874abde5655bec",
    h "f54da6c91a11e943fbd8c65013ad276c29570899",
    h "4adc44e76e446493389dafd5869ed115e19d9944",
    h "4ca20a6520e69f2e6ca298c08227a1272de3ad55",
    h "762267c77d836b43bb823875b469e8c6deff8271",
    h "c3690cfcc9dbd7992999ffeb0c8118bbafe7edd8",
    h "ea3745f3466a171f44dec6ed4d1e0ae108f9f417",
    h "0aab29ef7576e4d912d9ff2a34ef8489a614f2f2",
    h "aad92066134b3f1b6366e90e2a8294fe8c094627",
    h "d6737b11bc64925929d4d9f4cb1b4e1a9dd7b55d",
    h "77d53f994c5ef8ddbc3d675070e4dae89c4793d6",
    h "59394e24d89cc18e15bcf61e30b2cd8e927abfff",
    h "1ff19b27b8e9bd387a32964ea150227074e0f589",
    h "db9cb90ce5e4999d575b49e12de5a9d06599dc8f",
    h "d656ad0c826f0100677aedc5e25459e3d3bf2b61",
    h "ebb52c42921a6aefcd1cfcabe4cc740ac62a8658",
    h "af2687b2f3555e9163d65ceee2844b030141887f"]
  gates := [⟨false, 57⟩, ⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "0394a1b4d46f90a89b2611d359421d9cb207ffa3367fb7e318c6af0ba822c172de"

/-- The bytes of the script. -/
def script : Bytes := h "1415d1d3a59f5fc852d0ff202cb707a298d7f228f714bcb53878f764cb0d64b86f674b2a308e9f78f1e814fc3ce899f855c95c4675bb4ea27cb577f85457ac1419aa10b1e73923017b92ee783230af9cb0c0fb2d142c71921b5f6a57302971e8dd1458e46a20e791d714705dbb4ac6069f571d6cbb610b30fee14c6eb84414ec5cda2e473ce58a210e40c41ab0d1558f734e5a142a6351a2d23dad463144a4ade2a4c08350b606aa143bf652633e9478cc7657072cfe0f88a9ae0c56d314d02f15e20ba191a96e2d5019749ec8fdd1dadc7f149e73797e6b1afda7bf8ab48f1556a36abcf155b81457f3b621a1ce2905862210ad504f505864efbc591410ffb03a92f03c478be60e68d22b3a13e0c35ad814af63639db184e17c27390e2a3cc1b83c4db78f08144f2bb4c3553b06dd310ea16d1e11522cd0fddfef143767127f78aa92345edec5fab7b30e0342250b8414cde03ae45149f2b882dbd1e8f227eb61f193067a14e71fe512ce2cab88e4de0dd6fdc822daf8acc2c214c2fbee8d3a91a0637bd5f24ad9ec4db5fc30243014ec01ecbfff4ce61c7d21f424b7b8c227c9c83c7c14d013b53e3c4dbfad2685b45d5d97b8c2d88ea7cd14a57c28063c5ce9cbf8e34c28613c113c84e8865e14f1ff72679dccab59312b5a1021e6c2d969cf4bc714c7d34350a7bb12d65d299ee3be60193c39fc1e26147b237381da4153b6ab53aae512f29c2727ed828b149f55f42deac29eb922f8706f498efe547e1cd1681463645fe4934617044f65798795d1c7884c280cf314f0d61922471e353fd9723cc933b454f93fa5f18c14a29a48e966a05e71d33e11c904e605440f1ed131142e2930793e3db8d2bc4f5640e9ffb908db74338a14401a427e7bd78c090237f2c6408c4113972781cd14f14ba525dd27874b58944cebf1a733543232aa0c14320b8dacd2fd193e5f07c75c14315434d18f00671461483ee5dff2d971ac17abf009fafdec77ecc4b41437de6fd5307a2bdbe2b7e19955f16d9c5c2ac73c149d1c1fca90a4a9aa6ee5933e3186d68ac850be9114b9b6845510b63f4fad48d003bf693a989f77ff991424a6548d3a5fe95610323c40945fa07b7a4c75591418e067d03f26f40fdbca990ddfddcb7df46036191427592c48c5337e39cae3d78464e658d2b61fd00e14999b8d8c3d78aac548fa6d91a1b3c6f22900766e14f206981d6241088952ef3340bfe399cdeeba741914d342e37505f2a70a4ab3614543c14bcf7e8720cc14b7c01b3f845e30aeb80a03461a0b77de4d2129d314dfd96026cba2b0c9de7423c526e090dd1a4ac8ba1420c55827f6a747aa1ba0d486f7e15d7631864f2914e2d7b46127b55d21bcc5e383cde3f35d0a1de70114c48794354bd24e711277652857d371b4d04e134414e8d57c6232819f99554f06e4f42db68628c8454f142212631ba5b7ba7a0d14ec31def20af048ff596c141fcb20b24dbe865b88a0b54736e4a4c109533f7c14b32875ebe808e869717835e8159cfa5353a48309144dfd4df1ef90614eedb22d3615cc8a2691c8dd7f1491a09dc960827c46bb212cf7f04e6a2c4455cd7d14cdd6d4b797f1c1878e9a4adbf827c1a085642f8014b026033d1fc7c04837fa41eb8b4c3ed592c8053c143e299a4958b0c83edd6afa9d587c96236543b16314b3abdfd84331ed00e0cd56d0b82bb4aef586f2d114ca9a704b05c946ea0a6b9ce24d7eceef7e453b7d1487244b74cd500beec79bfc93d03b7da3bb139d88148a0450e6527539e1ed81eb586fb5dce1811ad25a14b3540a5ccb592df8ffde6fe87c68d3e8a9343b2514e11553a84b33a2363b0d1e8a4bd32fefe6e608961434e1d3121040bdfb0481b43e3845f1f375bc18db14510a12959479984abd8651ad14353f39df2dfedf14dfc604761dd232088838a20568846bf8ecc99b8314cc0dbe575f32abc127090a7d11f7271e3c33a5d214acff8495d57346ce682a758b4de6667bde5c23d014e7d4b67bbc08ed74285b056e81fc2ef647ffd7f914f7e76f64215375c3e3f8ed8111488aca57aacae814e844fbe15062e266019caa47dc06dcc6e7a533de14b45cd603ec5488b10c303412006611fef917a98914fc566568f076dae883485ee9f6f204d61d56709c14865ab8aa7fed2331009b975990874abde5655bec14f54da6c91a11e943fbd8c65013ad276c29570899144adc44e76e446493389dafd5869ed115e19d9944144ca20a6520e69f2e6ca298c08227a1272de3ad5514762267c77d836b43bb823875b469e8c6deff827114c3690cfcc9dbd7992999ffeb0c8118bbafe7edd814ea3745f3466a171f44dec6ed4d1e0ae108f9f417140aab29ef7576e4d912d9ff2a34ef8489a614f2f214aad92066134b3f1b6366e90e2a8294fe8c09462714d6737b11bc64925929d4d9f4cb1b4e1a9dd7b55d1477d53f994c5ef8ddbc3d675070e4dae89c4793d61459394e24d89cc18e15bcf61e30b2cd8e927abfff141ff19b27b8e9bd387a32964ea150227074e0f58914db9cb90ce5e4999d575b49e12de5a9d06599dc8f14d656ad0c826f0100677aedc5e25459e3d3bf2b6114ebb52c42921a6aefcd1cfcabe4cc740ac62a865814af2687b2f3555e9163d65ceee2844b030141887f015a7a7a015b79a988015d7a7a015e79a98801607a7a016179a98801637a7a016479a98801667a7a016779a98801697a7a016a79a988016c7a7a016d79a988016f7a7a017079a98801727a7a017379a98801757a7a017679a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201398878adabadad785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad210394a1b4d46f90a89b2611d359421d9cb207ffa3367fb7e318c6af0ba822c172deac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : parse script = some lock.prog.norm := by decide +kernel

theorem valid : lock.Valid := by unfold NPoolLock.Valid; decide +kernel

/-- Every commitment has 20 bytes: contract 4 makes it no number and contract 5 no key. -/
theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.gates.length = 10 ∧ lock.pool.length = 90 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contracts 4 and 5, and the first three contracts as every statement about a script: the gates'
items with an index in front of each, and a last item; the openings' hashes with some rest are a
rearrangement of the 90 commitments, so no pick took an item from under the pool; every gate's
four checks hold and `T` has exactly the gate's length; the last item verifies under the key; the
11 script codes are pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
theorem sound {n : ℕ} [Fact n.Prime] {Ty : Type} (E : Env n Ty) (hnumb : NumberBytes E)
    (hlong : LongNumberContract E) (hkey : KeyLengthContract E) (w : List Bytes)
    (hacc : BytesAccept E script w) :
    ∃ idx left rs last sepEnd, w = iflat idx rs ++ [last] ∧
      idx.length = lock.gates.length ∧ ((rs.map fun r => E.hash160 r.H) ++ left).Perm lock.pool ∧
      PGatesRun E lock.gatesOff 0 lock.gates rs sepEnd ∧ CheckSig E sepEnd last lock.fresh ∧
      ((chainPlaces 0 rs).map fun p => script.drop p).Pairwise (· ≠ ·) ∧
      (∀ (i : ℕ) (r : PRead), rs[i]? = some r →
        (chainPlaces 0 rs)[i]? = some r.posX ∧ (chainPlaces 0 rs)[i + 1]? = some r.posY) :=
  npool_bytes_chain E hnumb hlong hkey lock script parse_eq valid len20 chain w hacc

end ChainNoClamp88

end Gate
