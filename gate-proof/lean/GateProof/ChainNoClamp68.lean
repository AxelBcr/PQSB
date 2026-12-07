/-
ChainNoClamp68: the P2WSH lock without a clamp, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 68 of `qsb2/p2wsh.py`, branch `pqai-btc-main` at commit 44d80c3, built by
`script_of(coms, pub, limits, clamp=False)` from the public test label 'p2wsh no clamp check'. Its
secrets follow from that label: a test lock, never to be funded.

2,861 bytes, 9 gates that ask [58, 58, 58, 59, 59, 59, 59, 59, 59] bytes, 121 commitments, no clamp, each index next to
its gate's items, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser on these bytes (`decide +kernel`, no axiom). `sound` is `npool_bytes_chain` of
`NoClamp.lean` for them.
-/
import GateProof.NoClamp

namespace Gate

namespace ChainNoClamp68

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
    h "e641b90ef3b3858b9ecb8db1e212f9192fac4ae4",
    h "108d9700dc2dc46e1bab7bdbeac6a49c48068e56",
    h "0dab4e703b54f6e4a29579da8fe88d9bc4376ecd",
    h "f1a00ed07c89779c33b6760ef87a22e145bc0384",
    h "fd7a22b970f1f664869ce1b555ba939395758470",
    h "fa4f4d8a3cd27a6860775440596925e6364f4ed2",
    h "11758d764b292ee69237cd6b86add4c7e0c29c95",
    h "5931627b50f704b439e69b951a6d6570c5c08344",
    h "6a64248c451e34d7472462b1970e424b607edd7b",
    h "7e05a0e93cecf9a860ae38b65759dfc8dd4ec1fc",
    h "57518741cea4e224c0d58c75daa1a0e4b4a108e9",
    h "0e18072bc4b98e18a6c7eab6ad10a6a9d08bae91",
    h "81cc99c4f60f703d9edf471e677dbb465152e3b4",
    h "a67d989d08eba84c882fa13fb8b13bb48adc0db2",
    h "40a722ef470942f56b7f0283b9f6ab5d47e59594",
    h "47d42c1c2544d39d4f7b870cda18b05ce047fb44",
    h "94a40ba6cfea571716dc42a617752e3e21c70f4a",
    h "ffd90bd38b704f23d677f9d80b7120180880a198",
    h "9f1c330aaf7b78307042785a6fb77569d0aba6b4",
    h "1da58c2c1121451cb80251d5f2f661618397b546",
    h "083dc604f4ac3e1e4d10776dbfde9a3757ecf638",
    h "560709ba4c34d35fb2b36beae32b691eb53c50e8",
    h "8157a428ee9d6c5ad0b5336c3a40f17f76af8f52",
    h "831e1af48f3f83778ff6c7a17f09cdfd93df2682",
    h "0a6179f747fa456c7edbd63f1e4926b141bfa3fd",
    h "7b9df07b8192250f156252c22b93cf8186d1f9bf",
    h "1d2a23ff214e574cabb5df56f4c5da23784ab5bc",
    h "6af759fddfce42dbe581dc91ddec2ab299d0c879",
    h "96dbec1c404d21802227a5ff35370f68a0c56770",
    h "f738537a6046a86062a81bea34a1dc2bad093b50",
    h "c6dffe061f11ca920fd5005660f544e75f1860f9",
    h "f534a169d46674cb591c0d377cb52cfde6aae495",
    h "bb8dcb6835cdf5a1c9f61f6e02b1e23743386ca8",
    h "ee31fdb21edebf282eebc9a1e34bc9b529b11f29",
    h "92f1462180779e96d0e05a3f4341c36bf17309ae",
    h "1528f0399f2dfaae6a3ccd5332c0b8b7553221c9",
    h "139a0b2c35305d03f506fa589bf4f5378def391f",
    h "800c345cbaef36c4285baf567a6515382ec7f689",
    h "fe4438c68530aceee03a2e80b96624bfffe0ac5d",
    h "a743e2cb1d66bfbcdf3a69c2a2432054f4789ebc",
    h "e064c3f3a88185fb7d8aa0eb0c725ad85efb53ad",
    h "1febb03712c87aa03b3daee8a3eaaef0db8adcaa",
    h "70e2010baaf39068be4c083c279a64030a0588fe",
    h "bb6d0b5f1576b04ccbdae4209b4ef52c44e3356e",
    h "6659cff1366692a10bb8fab07d115d83fbddd1c7",
    h "021f39b6a1dd67f6a34d1af396744fbc154dfdce",
    h "da614dfc5a202f198010cd49b6535d0f9fdc26a3",
    h "b825c1f56580cfbcb4c218800e4d22781792faa1",
    h "6bb8b428bcebd49897861928f8b9c0d882a06386",
    h "77097544b1f5cda94806cc9d0623e152b2ba0f21",
    h "f2f43c4808f2a117e0d0980b6e5e85160190e3b7",
    h "e9d1f997a817fed7f088d5483568e56df8af5394",
    h "e19d7c8523c6d0494acb32945d73486fc0b4621c",
    h "1b1634d83de37f380417c4b219a64addceea8031",
    h "f60b69e8947c68afb1274bc210d0dce879648468",
    h "38b03454bc057aa97c1740e942c4b2384c622485",
    h "d435b5aa5eaf24ce3595e84b8bd458e7b5dbd050",
    h "4aaa7ebefde1ed708063645b7a5c99820b14f66c",
    h "704cd7fefdf79a710c9996965719f7b162dd9c7b",
    h "6d6c729744761efa5ccb3b6ffc8b53163ba4b3c4",
    h "6d244170e0ff6a22b28bc85c2d31d629c0f0b468",
    h "59464f78ce7340e3dbe79a9059c78da5b2fb13d6",
    h "9448afe0639ac1a3e09730c86e52256b27d3631d",
    h "3ad9d39db68a864348328ba784be3fa47b8b6e64",
    h "ae30878f351ca40b9458b8c326f22d98d3839dea",
    h "afb0f45235bd80df429d9305774325b248248ecb",
    h "6a1a135650dcb36bedd6f583c18abde532a3b79d",
    h "bf91dd3fc3a815605d47d23e712418ea34ee377a",
    h "e06cc97dd1213e67eb5e4c85f206c7ce5d4f2021",
    h "59fc5b3a293a63d1aa36c9b66913179f698bd8af",
    h "62353bf12b75676b9fe2607d1828f3cd51edbe5b",
    h "8c1a5cd721165409d5e49bbf965afe8c898b4c01",
    h "279c0ba8476f0938c2063a811f58c13ff1500c85",
    h "b0d8d17e7dab2953c80686b19ac7d02bbed6d726",
    h "e9f776a7b9baabbd191473b85d238c97b30158f8",
    h "4f8bc7434fb026604692260a870ea9be2ebd9c8d",
    h "43c419ff06cecf157c696efd56b1b85ec79c2959",
    h "d782d133b389034292bb15d93526411aeeaa1a5c",
    h "97fa2b269a1b3ba3922e905701257401bde4e434",
    h "7bedea3a0fd8277e37921127ad6f904c9633a487",
    h "e5cfc808cfbd4f6910a3e5bb7dcbbaa4328d8b40",
    h "41990c18bdc64bdabf932e5df815b42bbbb97f22",
    h "4977e283032c5f8456ed835d0b9e57fcb3bf4da0",
    h "d91a60b4fc5a1c15d75047b9bf39adb855e8a307",
    h "c725930c6f223aa77e95da13f864b69adf887fbc",
    h "9341f01e554fd2d8600dd4aaaac0f7defcb199f8",
    h "5180caea5ecdab71ecb93ad0e0e439086ad40106",
    h "ee56b5d8af4d662685e8a1ee23747295cc1075cf",
    h "e67c5d428857f3e1e867d260231a4604d9eab504",
    h "4085b3cd922d6eb4213ad39591f16aa74d6af0ad",
    h "281c31fb24b4f8c0c829511f799d75e36a689f88",
    h "6d15a4613a5f7102b0746a8fd19f159b0e1a5d8e",
    h "07bdb59fbb7f3a64abf9b587a744243a4c15b359",
    h "262d7c2367050e18b2c7cf5c1cadd89d9014d579",
    h "69b8263c14a1ffb608c99efb6580d294dec5ed7e",
    h "474712f0f03bb894cc0ba590ff23ec9ec850b5c1",
    h "20893e3a396bfd98571c5764008758f67de67a6d",
    h "b9ffc8cd3fcb2a28c3ee459f5efa32a028877e02",
    h "8f951b52229cc70c482a7135ea6a47ba898943e1",
    h "124059482e2c78df1d53a393c171b9bfe335a6ea",
    h "6dc156cbbed57ae13bb27a69b1ffc36467dd6b1a",
    h "39fab4ff7185694516267ba1643ac0768155f70f",
    h "467a708bd7ad0312e2044c560d2d193625b75450",
    h "eb569ecf20e05280fa81d2f3ded9250676d295ce",
    h "c90485a1633b9270d790c1dbc98c26306fc6a433",
    h "c32f6e1ba74c3a0eb2e9273985a642b720a6149c",
    h "99392f60fc45ead0c68a8ac958c94f9de7876b74",
    h "890b1f0064fa6faf85eb5cb89083846b43f4aa80",
    h "bc0a81d7d2a355e7635b73e56ed7043e9ad97571",
    h "0777eaa7d9049716cf43bbc0906bd7c4a45cc0ff",
    h "10cb8f3f0d83841db2e6644b08eddecf05dfe68b",
    h "a30020c4edb7b516e7315ac55289dfb5489e0d50",
    h "0edeae955303f4b2028a2cc1c9a9440e1e8f893b",
    h "e70ab33e4920657f3db6853f53ff801869c1d829",
    h "e6649fb640d59b7736c6e8c19bcb1e3c50b562d9",
    h "f4173d62ab112b31c69b47275c4d01bc101a616e",
    h "7b0845a2ed46f0cf313168a154931f4c88226522",
    h "ae5e2503e0eb1a9735bc7347829d7dcc59bd686c",
    h "e5d852d835f3b4b4a5424f9ea251b341a1cf2062",
    h "2b90f3eb650951c4b48e3083b6033d282abdb765",
    h "c260bd47e66d1025c5237263cdc499af40216eb3"]
  gates := [⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "02f0e89e29cfd2cf27946d82e6de5851db8907c39975c6bcda2ad67695f8c4d971"

/-- The bytes of the script. -/
def script : Bytes := h "14e641b90ef3b3858b9ecb8db1e212f9192fac4ae414108d9700dc2dc46e1bab7bdbeac6a49c48068e56140dab4e703b54f6e4a29579da8fe88d9bc4376ecd14f1a00ed07c89779c33b6760ef87a22e145bc038414fd7a22b970f1f664869ce1b555ba93939575847014fa4f4d8a3cd27a6860775440596925e6364f4ed21411758d764b292ee69237cd6b86add4c7e0c29c95145931627b50f704b439e69b951a6d6570c5c08344146a64248c451e34d7472462b1970e424b607edd7b147e05a0e93cecf9a860ae38b65759dfc8dd4ec1fc1457518741cea4e224c0d58c75daa1a0e4b4a108e9140e18072bc4b98e18a6c7eab6ad10a6a9d08bae911481cc99c4f60f703d9edf471e677dbb465152e3b414a67d989d08eba84c882fa13fb8b13bb48adc0db21440a722ef470942f56b7f0283b9f6ab5d47e595941447d42c1c2544d39d4f7b870cda18b05ce047fb441494a40ba6cfea571716dc42a617752e3e21c70f4a14ffd90bd38b704f23d677f9d80b7120180880a198149f1c330aaf7b78307042785a6fb77569d0aba6b4141da58c2c1121451cb80251d5f2f661618397b54614083dc604f4ac3e1e4d10776dbfde9a3757ecf63814560709ba4c34d35fb2b36beae32b691eb53c50e8148157a428ee9d6c5ad0b5336c3a40f17f76af8f5214831e1af48f3f83778ff6c7a17f09cdfd93df2682140a6179f747fa456c7edbd63f1e4926b141bfa3fd147b9df07b8192250f156252c22b93cf8186d1f9bf141d2a23ff214e574cabb5df56f4c5da23784ab5bc146af759fddfce42dbe581dc91ddec2ab299d0c8791496dbec1c404d21802227a5ff35370f68a0c5677014f738537a6046a86062a81bea34a1dc2bad093b5014c6dffe061f11ca920fd5005660f544e75f1860f914f534a169d46674cb591c0d377cb52cfde6aae49514bb8dcb6835cdf5a1c9f61f6e02b1e23743386ca814ee31fdb21edebf282eebc9a1e34bc9b529b11f291492f1462180779e96d0e05a3f4341c36bf17309ae141528f0399f2dfaae6a3ccd5332c0b8b7553221c914139a0b2c35305d03f506fa589bf4f5378def391f14800c345cbaef36c4285baf567a6515382ec7f68914fe4438c68530aceee03a2e80b96624bfffe0ac5d14a743e2cb1d66bfbcdf3a69c2a2432054f4789ebc14e064c3f3a88185fb7d8aa0eb0c725ad85efb53ad141febb03712c87aa03b3daee8a3eaaef0db8adcaa1470e2010baaf39068be4c083c279a64030a0588fe14bb6d0b5f1576b04ccbdae4209b4ef52c44e3356e146659cff1366692a10bb8fab07d115d83fbddd1c714021f39b6a1dd67f6a34d1af396744fbc154dfdce14da614dfc5a202f198010cd49b6535d0f9fdc26a314b825c1f56580cfbcb4c218800e4d22781792faa1146bb8b428bcebd49897861928f8b9c0d882a063861477097544b1f5cda94806cc9d0623e152b2ba0f2114f2f43c4808f2a117e0d0980b6e5e85160190e3b714e9d1f997a817fed7f088d5483568e56df8af539414e19d7c8523c6d0494acb32945d73486fc0b4621c141b1634d83de37f380417c4b219a64addceea803114f60b69e8947c68afb1274bc210d0dce8796484681438b03454bc057aa97c1740e942c4b2384c62248514d435b5aa5eaf24ce3595e84b8bd458e7b5dbd050144aaa7ebefde1ed708063645b7a5c99820b14f66c14704cd7fefdf79a710c9996965719f7b162dd9c7b146d6c729744761efa5ccb3b6ffc8b53163ba4b3c4146d244170e0ff6a22b28bc85c2d31d629c0f0b4681459464f78ce7340e3dbe79a9059c78da5b2fb13d6149448afe0639ac1a3e09730c86e52256b27d3631d143ad9d39db68a864348328ba784be3fa47b8b6e6414ae30878f351ca40b9458b8c326f22d98d3839dea14afb0f45235bd80df429d9305774325b248248ecb146a1a135650dcb36bedd6f583c18abde532a3b79d14bf91dd3fc3a815605d47d23e712418ea34ee377a14e06cc97dd1213e67eb5e4c85f206c7ce5d4f20211459fc5b3a293a63d1aa36c9b66913179f698bd8af1462353bf12b75676b9fe2607d1828f3cd51edbe5b148c1a5cd721165409d5e49bbf965afe8c898b4c0114279c0ba8476f0938c2063a811f58c13ff1500c8514b0d8d17e7dab2953c80686b19ac7d02bbed6d72614e9f776a7b9baabbd191473b85d238c97b30158f8144f8bc7434fb026604692260a870ea9be2ebd9c8d1443c419ff06cecf157c696efd56b1b85ec79c295914d782d133b389034292bb15d93526411aeeaa1a5c1497fa2b269a1b3ba3922e905701257401bde4e434147bedea3a0fd8277e37921127ad6f904c9633a48714e5cfc808cfbd4f6910a3e5bb7dcbbaa4328d8b401441990c18bdc64bdabf932e5df815b42bbbb97f22144977e283032c5f8456ed835d0b9e57fcb3bf4da014d91a60b4fc5a1c15d75047b9bf39adb855e8a30714c725930c6f223aa77e95da13f864b69adf887fbc149341f01e554fd2d8600dd4aaaac0f7defcb199f8145180caea5ecdab71ecb93ad0e0e439086ad4010614ee56b5d8af4d662685e8a1ee23747295cc1075cf14e67c5d428857f3e1e867d260231a4604d9eab504144085b3cd922d6eb4213ad39591f16aa74d6af0ad14281c31fb24b4f8c0c829511f799d75e36a689f88146d15a4613a5f7102b0746a8fd19f159b0e1a5d8e1407bdb59fbb7f3a64abf9b587a744243a4c15b35914262d7c2367050e18b2c7cf5c1cadd89d9014d5791469b8263c14a1ffb608c99efb6580d294dec5ed7e14474712f0f03bb894cc0ba590ff23ec9ec850b5c11420893e3a396bfd98571c5764008758f67de67a6d14b9ffc8cd3fcb2a28c3ee459f5efa32a028877e02148f951b52229cc70c482a7135ea6a47ba898943e114124059482e2c78df1d53a393c171b9bfe335a6ea146dc156cbbed57ae13bb27a69b1ffc36467dd6b1a1439fab4ff7185694516267ba1643ac0768155f70f14467a708bd7ad0312e2044c560d2d193625b7545014eb569ecf20e05280fa81d2f3ded9250676d295ce14c90485a1633b9270d790c1dbc98c26306fc6a43314c32f6e1ba74c3a0eb2e9273985a642b720a6149c1499392f60fc45ead0c68a8ac958c94f9de7876b7414890b1f0064fa6faf85eb5cb89083846b43f4aa8014bc0a81d7d2a355e7635b73e56ed7043e9ad97571140777eaa7d9049716cf43bbc0906bd7c4a45cc0ff1410cb8f3f0d83841db2e6644b08eddecf05dfe68b14a30020c4edb7b516e7315ac55289dfb5489e0d50140edeae955303f4b2028a2cc1c9a9440e1e8f893b14e70ab33e4920657f3db6853f53ff801869c1d82914e6649fb640d59b7736c6e8c19bcb1e3c50b562d914f4173d62ab112b31c69b47275c4d01bc101a616e147b0845a2ed46f0cf313168a154931f4c8822652214ae5e2503e0eb1a9735bc7347829d7dcc59bd686c14e5d852d835f3b4b4a5424f9ea251b341a1cf2062142b90f3eb650951c4b48e3083b6033d282abdb76514c260bd47e66d1025c5237263cdc499af40216eb301797a7a017a79a988017c7a7a017d79a988017f7a7a02800079a9880282007a7a02830079a9880285007a7a02860079a9880288007a7a02890079a988028b007a7a028c0079a988028e007a7a028f0079a9880291007a7a02920079a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2102f0e89e29cfd2cf27946d82e6de5851db8907c39975c6bcda2ad67695f8c4d971ac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : parse script = some lock.prog.norm := by decide +kernel

theorem valid : lock.Valid := by unfold NPoolLock.Valid; decide +kernel

/-- Every commitment has 20 bytes: contract 4 makes it no number and contract 5 no key. -/
theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.gates.length = 9 ∧ lock.pool.length = 121 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contracts 4 and 5, and the first three contracts as every statement about a script: the gates'
items with an index in front of each, and a last item; the openings' hashes with some rest are a
rearrangement of the 121 commitments, so no pick took an item from under the pool; every gate's
four checks hold and `T` has exactly the gate's length; the last item verifies under the key; the
10 script codes are pairwise different; and gate `i` takes the places `i` and `i + 1`. -/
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

end ChainNoClamp68

end Gate
