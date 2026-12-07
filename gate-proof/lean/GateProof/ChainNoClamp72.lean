/-
ChainNoClamp72: the P2WSH lock without a clamp, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 72 of `qsb2/p2wsh.py`, branch `pqai-btc-main` at commit 44d80c3, built by
`script_of(coms, pub, limits, clamp=False)` from the public test label 'p2wsh no clamp check'. Its
secrets follow from that label: a test lock, never to be funded.

2,205 bytes, 10 gates that ask [58, 58, 58, 59, 59, 59, 59, 59, 59, 59] bytes, 90 commitments, no clamp, each index next to
its gate's items, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser on these bytes (`decide +kernel`, no axiom). `sound` is `npool_bytes_chain` of
`NoClamp.lean` for them.
-/
import GateProof.NoClamp

namespace Gate

namespace ChainNoClamp72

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
    h "1cd5349e6d347c1adcc03daf70578995b4dd94a8",
    h "6a33c8e89ad3127d1e90d50b44eb647f4f9eb3fc",
    h "dfd7b57f7b87d5b5b28a2230d42574c57d29a770",
    h "5e680c778627db0ca598067d1e72aab4de6b77dd",
    h "e4ee86252f58bef1db24cd648e387694fe288500",
    h "457f5ac2684bd17952df812211fcb5dba9c7187f",
    h "f33eda31ac25538e626f60bb220929f6df2d5778",
    h "9796d6c130188cf650c7bdd61ab07363351021ed",
    h "8feb5240db0973055573aef02dd54a4dd17043af",
    h "9a989c5a2f807b0ad579902701140097473fa0b8",
    h "3cddb190f48a549cb8eff9a4e6e39a0443dfb701",
    h "3d61d6c3d20d77835a1efa649bafe998333f3d8e",
    h "d850859536facbadd5f91f148a209f723ffeaac9",
    h "85066f7bfa3bcd887d474de4199791835dbca4b1",
    h "af5e1637fa07dc71b81a9d1cf478dfb6c05c936d",
    h "7b0d34990d6e6d1d3fd465ad110bc8f46adb0e87",
    h "65c83c269cf37b862396d6b597adf31507fe92be",
    h "0f3584fb97505947c16a680b0060f7d65e2042b2",
    h "d1e8ccb168e8558a23851642f1f88c0d05c327fb",
    h "1e152a54c9a9f2528d23fc5d9ff27af6252a5ef2",
    h "88985fd75a46f7e17f8e0b2ee1bb5c76c148026f",
    h "9297ba0f1cd463b21d48d01a2d859f814cdd708a",
    h "a1efe6d3340f7553134deccbc501585772c4f1d3",
    h "efb9a7bd5c1fdfc3c0286c08036e96311b2175b1",
    h "aed025b240c28daecc1ea7b49efb52cd8b5d3595",
    h "65ddedb08a5b59f9286800d9025a555bec34e8a8",
    h "7aceb1aacb721b0e3cb35e3deea7f0e5bb36d573",
    h "d096718a805ec6f94e08d01cfc9f5e4a114725f0",
    h "6e3bbfd0308aed356513cc7caa2eb550ab9cb25b",
    h "2c328256788569917661117b73b1cd54f90b9b43",
    h "6d115f91ce56b4d064410f7779b3a574a0edb6a8",
    h "ac342d55f070eaa181d0038523ed010168ac29cd",
    h "2a4e03cf3ae1eebf44a817313adede59595f8792",
    h "f69d3216dbab1723b03cd2bfb2176c7dce5bcbf1",
    h "1b7490be1addabdc782a96c0f993b0b5cbef8d05",
    h "2b06ee68d6b0649618107676461a207db64fd5df",
    h "511bb2c48d38e8e7068251e44ab2563b01c942fb",
    h "168fd87a824f120c1533ad485896d5f754a1ca37",
    h "f9400d19f1208b16dcfbce50b214a456471e1220",
    h "6d06f9df841dbb6337d9f69a1161e708676b3828",
    h "f9b0a32d3ccdc8eee3af9418757b305fda79cabe",
    h "454516b706bd04615617eed24765b02b46035e8e",
    h "b689d26cfff08145a9e4b006180dde2d7abe41e8",
    h "0249149b5a9a0bb6c93ceb2eef21d5dec52d8a75",
    h "959a0ef5581ae5f02ea47657a567286f43b67ac9",
    h "04adfc20c2e18d916258d59be39c9ea2c28d98ef",
    h "7a457bf2955deea67cf08ccab8a0057357396327",
    h "6dbcf19cafeb3e46df87f48d8825747e736baa53",
    h "ff4cb6948f4247e78d20d8056c71e42cf9128c23",
    h "3e14440144c971b91cc28f4963e5e6b6b9ae139a",
    h "1886c892dd86e2bf6f2ab084365d427a6dfb2bee",
    h "acd41c9300ed15bf930b679b9f8764f40198a5d8",
    h "e9590fdf64ee2569fb34a0fdbb52cfafadd08429",
    h "feb1e8022995e443af290f3f78a25d8a76d28e65",
    h "7de3b8a7f3c4141dade7a1359cc355b985e77c5e",
    h "177bddf152a535e16a930452602700a585445bf5",
    h "35cfc78b3b526874792bfbbf59581e345cf4104f",
    h "2389b01d7aaa6cfbae08d67997560b6ada39a99d",
    h "fa5c119493b36c9da396959fc5bc396b23bc1313",
    h "d728934df00b13251877b5db5e08ee65c106450b",
    h "c86baf8a54d35003c0b730d786c07d62de470b31",
    h "acf53ad91af39f3ec2b57693928b627e27df9c29",
    h "17cef79dc8b5198f9377836bcdf1e6cb259b54b8",
    h "557345363a05a75b0e2304a7b0755a4bc90eb332",
    h "3faf9198340a074306653ec655dca490212bd592",
    h "a32cd1622d855bdf5dbd789651ba183be24aeb92",
    h "96c7243032901eced42e2bec09e92a4c8dd9586f",
    h "6ce39f8d127be0acf11edf012d18c5bd37e0e9eb",
    h "8953c6434622856c3cff8de3b87861d03c9e7147",
    h "a6644c45fd0d7ed956c66e772defa389f54c4b5f",
    h "d18a3d414de1787f407fd4341a1a31de075e38ab",
    h "85d3037bf9c9e9be950abb3d5aeb3181528dfc1c",
    h "3308bbb6da0057ab431c7ce15cb72daded012af7",
    h "0735d6699996b1d8b18c2fb77bf641eee7f0bfc0",
    h "4009498f3f64a9e3477ff268a232efca9816e912",
    h "cbfd6e5c68de39479a3479874faac63d5fe7000d",
    h "1a2e856bc8f00af3f2322789bd61beb1a20f692a",
    h "c8e0b7bdcf9c790e1bfe119399e5f28f3be19a5c",
    h "865549704eee34f6442e05ed54597fe8ed01fafb",
    h "712324cecc81e21f49f217f4d669def9a0d48173",
    h "79ea96539ae4b9ef8083d19b55b6e611fd8a0924",
    h "3fdf820ec1571166d7a6a85fc6efd5bf8f49349a",
    h "7621143b0dbe6799576d1ebf1554237c5d81c6b1",
    h "53e1e30ac3e07a6a26f59c0d88785025c2a02338",
    h "54897f3daed6587310e2284bb50af299539138de",
    h "6936382341ca43b55a24dde7a1033bc271a54eea",
    h "784f0fad025fef994b51d513c874135e1a5614e1",
    h "71ab6afb5a91226a4cf159367d24514ed4568d88",
    h "eb2dac59435bc1872b588ff51b1ec7b6682ab29c",
    h "ea7f708cd9472a3290ae6de3bb4b238051b604ee"]
  gates := [⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "03f95f12d7ec8ee3a6a07e56727bbbe9c77975858dfdbb487e1313277e8dd15c03"

/-- The bytes of the script. -/
def script : Bytes := h "141cd5349e6d347c1adcc03daf70578995b4dd94a8146a33c8e89ad3127d1e90d50b44eb647f4f9eb3fc14dfd7b57f7b87d5b5b28a2230d42574c57d29a770145e680c778627db0ca598067d1e72aab4de6b77dd14e4ee86252f58bef1db24cd648e387694fe28850014457f5ac2684bd17952df812211fcb5dba9c7187f14f33eda31ac25538e626f60bb220929f6df2d5778149796d6c130188cf650c7bdd61ab07363351021ed148feb5240db0973055573aef02dd54a4dd17043af149a989c5a2f807b0ad579902701140097473fa0b8143cddb190f48a549cb8eff9a4e6e39a0443dfb701143d61d6c3d20d77835a1efa649bafe998333f3d8e14d850859536facbadd5f91f148a209f723ffeaac91485066f7bfa3bcd887d474de4199791835dbca4b114af5e1637fa07dc71b81a9d1cf478dfb6c05c936d147b0d34990d6e6d1d3fd465ad110bc8f46adb0e871465c83c269cf37b862396d6b597adf31507fe92be140f3584fb97505947c16a680b0060f7d65e2042b214d1e8ccb168e8558a23851642f1f88c0d05c327fb141e152a54c9a9f2528d23fc5d9ff27af6252a5ef21488985fd75a46f7e17f8e0b2ee1bb5c76c148026f149297ba0f1cd463b21d48d01a2d859f814cdd708a14a1efe6d3340f7553134deccbc501585772c4f1d314efb9a7bd5c1fdfc3c0286c08036e96311b2175b114aed025b240c28daecc1ea7b49efb52cd8b5d35951465ddedb08a5b59f9286800d9025a555bec34e8a8147aceb1aacb721b0e3cb35e3deea7f0e5bb36d57314d096718a805ec6f94e08d01cfc9f5e4a114725f0146e3bbfd0308aed356513cc7caa2eb550ab9cb25b142c328256788569917661117b73b1cd54f90b9b43146d115f91ce56b4d064410f7779b3a574a0edb6a814ac342d55f070eaa181d0038523ed010168ac29cd142a4e03cf3ae1eebf44a817313adede59595f879214f69d3216dbab1723b03cd2bfb2176c7dce5bcbf1141b7490be1addabdc782a96c0f993b0b5cbef8d05142b06ee68d6b0649618107676461a207db64fd5df14511bb2c48d38e8e7068251e44ab2563b01c942fb14168fd87a824f120c1533ad485896d5f754a1ca3714f9400d19f1208b16dcfbce50b214a456471e1220146d06f9df841dbb6337d9f69a1161e708676b382814f9b0a32d3ccdc8eee3af9418757b305fda79cabe14454516b706bd04615617eed24765b02b46035e8e14b689d26cfff08145a9e4b006180dde2d7abe41e8140249149b5a9a0bb6c93ceb2eef21d5dec52d8a7514959a0ef5581ae5f02ea47657a567286f43b67ac91404adfc20c2e18d916258d59be39c9ea2c28d98ef147a457bf2955deea67cf08ccab8a0057357396327146dbcf19cafeb3e46df87f48d8825747e736baa5314ff4cb6948f4247e78d20d8056c71e42cf9128c23143e14440144c971b91cc28f4963e5e6b6b9ae139a141886c892dd86e2bf6f2ab084365d427a6dfb2bee14acd41c9300ed15bf930b679b9f8764f40198a5d814e9590fdf64ee2569fb34a0fdbb52cfafadd0842914feb1e8022995e443af290f3f78a25d8a76d28e65147de3b8a7f3c4141dade7a1359cc355b985e77c5e14177bddf152a535e16a930452602700a585445bf51435cfc78b3b526874792bfbbf59581e345cf4104f142389b01d7aaa6cfbae08d67997560b6ada39a99d14fa5c119493b36c9da396959fc5bc396b23bc131314d728934df00b13251877b5db5e08ee65c106450b14c86baf8a54d35003c0b730d786c07d62de470b3114acf53ad91af39f3ec2b57693928b627e27df9c291417cef79dc8b5198f9377836bcdf1e6cb259b54b814557345363a05a75b0e2304a7b0755a4bc90eb332143faf9198340a074306653ec655dca490212bd59214a32cd1622d855bdf5dbd789651ba183be24aeb921496c7243032901eced42e2bec09e92a4c8dd9586f146ce39f8d127be0acf11edf012d18c5bd37e0e9eb148953c6434622856c3cff8de3b87861d03c9e714714a6644c45fd0d7ed956c66e772defa389f54c4b5f14d18a3d414de1787f407fd4341a1a31de075e38ab1485d3037bf9c9e9be950abb3d5aeb3181528dfc1c143308bbb6da0057ab431c7ce15cb72daded012af7140735d6699996b1d8b18c2fb77bf641eee7f0bfc0144009498f3f64a9e3477ff268a232efca9816e91214cbfd6e5c68de39479a3479874faac63d5fe7000d141a2e856bc8f00af3f2322789bd61beb1a20f692a14c8e0b7bdcf9c790e1bfe119399e5f28f3be19a5c14865549704eee34f6442e05ed54597fe8ed01fafb14712324cecc81e21f49f217f4d669def9a0d481731479ea96539ae4b9ef8083d19b55b6e611fd8a0924143fdf820ec1571166d7a6a85fc6efd5bf8f49349a147621143b0dbe6799576d1ebf1554237c5d81c6b11453e1e30ac3e07a6a26f59c0d88785025c2a023381454897f3daed6587310e2284bb50af299539138de146936382341ca43b55a24dde7a1033bc271a54eea14784f0fad025fef994b51d513c874135e1a5614e11471ab6afb5a91226a4cf159367d24514ed4568d8814eb2dac59435bc1872b588ff51b1ec7b6682ab29c14ea7f708cd9472a3290ae6de3bb4b238051b604ee015a7a7a015b79a988015d7a7a015e79a98801607a7a016179a98801637a7a016479a98801667a7a016779a98801697a7a016a79a988016c7a7a016d79a988016f7a7a017079a98801727a7a017379a98801757a7a017679a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2103f95f12d7ec8ee3a6a07e56727bbbe9c77975858dfdbb487e1313277e8dd15c03ac"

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

end ChainNoClamp72

end Gate
