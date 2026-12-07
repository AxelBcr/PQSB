/-
PinLevel77: the P2WSH lock with pins, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 77 of `qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit 36660a8, built by
`script_of(coms, pub, limits, k)` from the public test label 'p2wsh pins check'. Its
secrets follow from that label: a test lock, never to be funded.

2,402 bytes, 8 gates that ask [56, 59, 59, 59, 59, 59, 59, 59] bytes, 99 commitments, pins at the first 5
positions, no clamp, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser of `PinsBytes.lean` on these bytes (`decide +kernel`, no axiom). `sound` is
`pin_bytes_chain` for them.
-/
import GateProof.PinsBytes

namespace Gate

namespace PinLevel77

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
    h "db239b07b99088f25a55b81ea56d94281d4d3c94",
    h "e2fbe9fbbff2f226e21892b88fee1645f602ecf0",
    h "aee214b651b966071d90694d1cbcc23d1d70d6f9",
    h "d718a74acd7c356f51a5f473ebcf79a6d7794394",
    h "b1be8dcb77e899693bffa59bd2c8d4b5f60138a0",
    h "26b2358f4c7db46829d95d214f0bd4a5fc259af0",
    h "bc89f165428a4dad59a3977de3a220e898804721",
    h "e68b0f1839f514c510a0fb0d39e1afec91e50c3e",
    h "d8a08e3d3ceaf397685f80890467951699b6ef9c",
    h "a37c664dbc2b365bf00273c4459dbf7ffa2720c0",
    h "155591bdd96396a9c0d8d9b50687ffcc27dd51fc",
    h "eb4065c43bdf155bbaf4cf1d86513bf9018d2630",
    h "ba854fc309dad5b4df6ff4689f2e3e93950ed70c",
    h "fdeba73433bf657886b977dd7b1f438b5a2f3dbc",
    h "c03fcb58c38fb7261903f0a93f18ca097564cb18",
    h "af1ffcaa1c4a69babc164e0bf9f60e34ecb7675e",
    h "5465e064f27bb760adcff881fb0179c6cd4953a0",
    h "abd45582cdbb827dd0b1ad1b5f4336218679d326",
    h "5c1dab469c2055a6362da127a06ff2e17a58a1a0",
    h "8349b2566e219b6e24dd01898ca78871931b9012",
    h "c44e1a3296700a12cab359fb94495ff3efdd98ef",
    h "61147b35f93885f957d3073f4312a85ce1e6c4a0",
    h "30077d2132fa189c79c0f0bc3dc2098e49b9560b",
    h "05b5a5cf5f88d5b993747a36d0c6c84574d13d42",
    h "a852ea9698b8f64c68130597aef0fa07c24d50ce",
    h "e28e1aad8e59b41c6f7d9e5897aad58267fe39e4",
    h "7ff52993bcdf27669d43d3b87500343e943d334f",
    h "cb648439931aee56cbaa13147fe401efcb6c4690",
    h "e5cb055dbe4247506f4c3cf1dee43d40271d0a38",
    h "439e6aedf69878fc327ac97f82af7db5642b747a",
    h "91e98c635eb8e0626d7a0ef52b58206023651cf8",
    h "71c0849ac46d83fe17680c1ac6afbdc6c2ef0255",
    h "079e226f570938a41a8765102f6aa6dab91dedba",
    h "b082d318717255e07624f214b57c722da2970da3",
    h "a72c57a69b9dd1f6da0fec061405a891e85a75be",
    h "c901094d7f88d98d5a92705366958d4998b09375",
    h "4a01c8d9044c3d3f2a820cfe96312a24eec48cef",
    h "964b9ae0a91336059b3e247e1f8c19266d04d877",
    h "cad5c4fe5fe29faa22e7b699af0a55d0ec7acf2e",
    h "98231808e43c4ac671e49e9132de3b7c5ad69853",
    h "cf6e6ee7527e6be904c3ab5437aa18254998d4a8",
    h "aac99d27170a8f6e5a64bd018f28118c9fc8775b",
    h "599c1797a6bf16a0f6d2a42b64068e56c85908ba",
    h "e91b85915aae71a4dfd7add9017de005093b62f3",
    h "993b09ca91634f26b10372d56c71d82c6336ad04",
    h "81341d3a3537421d8c522e9e63e7b74e843aafa5",
    h "72e5f7e0ed8ec92d2a19a5aa64d49c6071be17f2",
    h "fcb202641b721c0089c37be2ecc02294d2712d8a",
    h "1971ffc63537647cd6292ab2f668d330a2240e80",
    h "a39f9003ccf23b07743efb9098fb0b604be6c3bb",
    h "e05eec502ae38fd1f56f686a052736f35f99a1dc",
    h "21ac808002f8a16624a28a21d2927efa3fa6d570",
    h "97c102d4233cc88cb7281c7b1462cd2b6a876eab",
    h "61ce16970749e44bcf7d912292a7e05b9f0bb648",
    h "9f43e707fe4cf1886f14729400abde3309991939",
    h "b9407827270e5d1bb0504e885669e597637400c4",
    h "46a91044634c800fb0e0d3e20dec634cc6750226",
    h "7e1c903c673b8d5e2315b4e069c40fc564b1485e",
    h "042f8272c513570e74676124403c7c6512921aa4",
    h "71a468c8e3142bb7562506fed3dd8562b9d7db43",
    h "bdf54940e9a9f3524848b47937b078adc5b70beb",
    h "5a2e2becdecae2b9f6aed53707dda5fb2b2f00e4",
    h "27d58b97a9e33c6594bb7ca1a35806c190b2b304",
    h "4b3427e0a155ca1e7afca5a0da76d07ca5b8f42e",
    h "909b9459a76b09d0b376f25105e12164838b4df7",
    h "2f2e3764b9b98e8034bc1a548b509b21f81bfcd2",
    h "2de00d01e1b89e6d8276b68d3ed4f37be35bc9f4",
    h "0fb4898dd9e3937174e09e5b6ee22d9981d69335",
    h "acb3a16e92b833242940e10986af40b2e0c1feae",
    h "68451c11d236a4f3f2e66ec498830cab3742039d",
    h "4607e5620407be8e2e25c88d4c5663f1bd3da8d7",
    h "47200c09011502782f9087aecbaf1d9f0a86e999",
    h "bdc32af14d9381eb4c369815941d8f72152c5c60",
    h "950f12940dbe219f69dd9c20bec3b4ccbe27b5b5",
    h "7c66a6e5c1bb87c263b1f3671177dd891193aaa6",
    h "6564372ce2efc19dc1b352c7026bcfc8fae9c4fd",
    h "b4ed5c972e7c273d7e799f93bda1cebacbb4430b",
    h "4622190eab0d4af50bc6c05e365a02145b4db75d",
    h "95ce38d0c7aa80ab94c835cd744459d61500f332",
    h "55689b9044d0fd9e87318b88f651cd52c78b5d42",
    h "2511eb63c3b403b8457b6231a0813b339cd27f1b",
    h "62649369ead45fbd22f1ef01dde5904f1a05241d",
    h "da1211eb595512cd98f9827068114cf2ce6c1203",
    h "7a4c2fbbc5689cf28a8fbff305406729c3465395",
    h "ca71b45e1ddae92ee5f06c72ff9e75539740ca29",
    h "48d1b8120546fccb829747c1560bee721bf0d5d5",
    h "21d3276b24581fd15d856d0e68f68924514ac3dc",
    h "19693cfc888f6c3be959a7e816aa7ca18e18b68f",
    h "5fd75338351441a6a22ffc824708f104a6de8bec",
    h "a0741e2d34c9122c256c7f08921bd02ba6366713",
    h "ec98dc60304268b939a4bb15f712fe1314571e47",
    h "bfc770f7a65d93c2297b2d99c04117e84dbb7851",
    h "5e22d061e062f7ecf0b5c378952c359b90019f9d",
    h "4fd22d84cbe681734683a5a09d28badd87a98dc6",
    h "61bd632bd3cdc8723da5275c5edcc7039a9b326a",
    h "69f749e07c734db14198ea8f3cc755bf83cda813",
    h "9f826a9e42af5af671f099f415dc56c2197760ff",
    h "a20c899144f1cc3d31e689bb173a8d4a697d7cda",
    h "c2973dd5ed66316ca68c5bd633db28c73dff860e"]
  k := 5
  gates := [⟨false, 56⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "034008e010e9be92787653bf596a403009bbeab5ab757627030241795f2f916499"

/-- The bytes of the script. -/
def script : Bytes := h "14db239b07b99088f25a55b81ea56d94281d4d3c9414e2fbe9fbbff2f226e21892b88fee1645f602ecf014aee214b651b966071d90694d1cbcc23d1d70d6f914d718a74acd7c356f51a5f473ebcf79a6d779439414b1be8dcb77e899693bffa59bd2c8d4b5f60138a01426b2358f4c7db46829d95d214f0bd4a5fc259af014bc89f165428a4dad59a3977de3a220e89880472114e68b0f1839f514c510a0fb0d39e1afec91e50c3e14d8a08e3d3ceaf397685f80890467951699b6ef9c14a37c664dbc2b365bf00273c4459dbf7ffa2720c014155591bdd96396a9c0d8d9b50687ffcc27dd51fc14eb4065c43bdf155bbaf4cf1d86513bf9018d263014ba854fc309dad5b4df6ff4689f2e3e93950ed70c14fdeba73433bf657886b977dd7b1f438b5a2f3dbc14c03fcb58c38fb7261903f0a93f18ca097564cb1814af1ffcaa1c4a69babc164e0bf9f60e34ecb7675e145465e064f27bb760adcff881fb0179c6cd4953a014abd45582cdbb827dd0b1ad1b5f4336218679d326145c1dab469c2055a6362da127a06ff2e17a58a1a0148349b2566e219b6e24dd01898ca78871931b901214c44e1a3296700a12cab359fb94495ff3efdd98ef1461147b35f93885f957d3073f4312a85ce1e6c4a01430077d2132fa189c79c0f0bc3dc2098e49b9560b1405b5a5cf5f88d5b993747a36d0c6c84574d13d4214a852ea9698b8f64c68130597aef0fa07c24d50ce14e28e1aad8e59b41c6f7d9e5897aad58267fe39e4147ff52993bcdf27669d43d3b87500343e943d334f14cb648439931aee56cbaa13147fe401efcb6c469014e5cb055dbe4247506f4c3cf1dee43d40271d0a3814439e6aedf69878fc327ac97f82af7db5642b747a1491e98c635eb8e0626d7a0ef52b58206023651cf81471c0849ac46d83fe17680c1ac6afbdc6c2ef025514079e226f570938a41a8765102f6aa6dab91dedba14b082d318717255e07624f214b57c722da2970da314a72c57a69b9dd1f6da0fec061405a891e85a75be14c901094d7f88d98d5a92705366958d4998b09375144a01c8d9044c3d3f2a820cfe96312a24eec48cef14964b9ae0a91336059b3e247e1f8c19266d04d87714cad5c4fe5fe29faa22e7b699af0a55d0ec7acf2e1498231808e43c4ac671e49e9132de3b7c5ad6985314cf6e6ee7527e6be904c3ab5437aa18254998d4a814aac99d27170a8f6e5a64bd018f28118c9fc8775b14599c1797a6bf16a0f6d2a42b64068e56c85908ba14e91b85915aae71a4dfd7add9017de005093b62f314993b09ca91634f26b10372d56c71d82c6336ad041481341d3a3537421d8c522e9e63e7b74e843aafa51472e5f7e0ed8ec92d2a19a5aa64d49c6071be17f214fcb202641b721c0089c37be2ecc02294d2712d8a141971ffc63537647cd6292ab2f668d330a2240e8014a39f9003ccf23b07743efb9098fb0b604be6c3bb14e05eec502ae38fd1f56f686a052736f35f99a1dc1421ac808002f8a16624a28a21d2927efa3fa6d5701497c102d4233cc88cb7281c7b1462cd2b6a876eab1461ce16970749e44bcf7d912292a7e05b9f0bb648149f43e707fe4cf1886f14729400abde330999193914b9407827270e5d1bb0504e885669e597637400c41446a91044634c800fb0e0d3e20dec634cc6750226147e1c903c673b8d5e2315b4e069c40fc564b1485e14042f8272c513570e74676124403c7c6512921aa41471a468c8e3142bb7562506fed3dd8562b9d7db4314bdf54940e9a9f3524848b47937b078adc5b70beb145a2e2becdecae2b9f6aed53707dda5fb2b2f00e41427d58b97a9e33c6594bb7ca1a35806c190b2b304144b3427e0a155ca1e7afca5a0da76d07ca5b8f42e14909b9459a76b09d0b376f25105e12164838b4df7142f2e3764b9b98e8034bc1a548b509b21f81bfcd2142de00d01e1b89e6d8276b68d3ed4f37be35bc9f4140fb4898dd9e3937174e09e5b6ee22d9981d6933514acb3a16e92b833242940e10986af40b2e0c1feae1468451c11d236a4f3f2e66ec498830cab3742039d144607e5620407be8e2e25c88d4c5663f1bd3da8d71447200c09011502782f9087aecbaf1d9f0a86e99914bdc32af14d9381eb4c369815941d8f72152c5c6014950f12940dbe219f69dd9c20bec3b4ccbe27b5b5147c66a6e5c1bb87c263b1f3671177dd891193aaa6146564372ce2efc19dc1b352c7026bcfc8fae9c4fd14b4ed5c972e7c273d7e799f93bda1cebacbb4430b144622190eab0d4af50bc6c05e365a02145b4db75d1495ce38d0c7aa80ab94c835cd744459d61500f3321455689b9044d0fd9e87318b88f651cd52c78b5d42142511eb63c3b403b8457b6231a0813b339cd27f1b1462649369ead45fbd22f1ef01dde5904f1a05241d14da1211eb595512cd98f9827068114cf2ce6c1203147a4c2fbbc5689cf28a8fbff305406729c346539514ca71b45e1ddae92ee5f06c72ff9e75539740ca291448d1b8120546fccb829747c1560bee721bf0d5d51421d3276b24581fd15d856d0e68f68924514ac3dc1419693cfc888f6c3be959a7e816aa7ca18e18b68f145fd75338351441a6a22ffc824708f104a6de8bec14a0741e2d34c9122c256c7f08921bd02ba636671314ec98dc60304268b939a4bb15f712fe1314571e4714bfc770f7a65d93c2297b2d99c04117e84dbb7851145e22d061e062f7ecf0b5c378952c359b90019f9d144fd22d84cbe681734683a5a09d28badd87a98dc61461bd632bd3cdc8723da5275c5edcc7039a9b326a1469f749e07c734db14198ea8f3cc755bf83cda813149f826a9e42af5af671f099f415dc56c2197760ff14a20c899144f1cc3d31e689bb173a8d4a697d7cda14c2973dd5ed66316ca68c5bd633db28c73dff860e0163797a016579a98801627a7a01667aa6880165797a016779a98801647a51937a01687aa6880167797a016979a98801667a52937a016a7aa6880169797a016b79a98801687a53937a016c7aa688016b797a016d79a988016a7a54937a016e7aa688016d7a7a016e79a98801707a7a017179a98801737a7a017479a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201388878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21034008e010e9be92787653bf596a403009bbeab5ab757627030241795f2f916499ac"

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

end PinLevel77

end Gate
