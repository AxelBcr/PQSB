/-
ChainNoClamp64: the P2WSH lock without a clamp, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 64 of `qsb2/p2wsh.py`, branch `pqai-btc-main` at commit 44d80c3, built by
`script_of(coms, pub, limits, clamp=False)` from the public test label 'p2wsh no clamp check'. Its
secrets follow from that label: a test lock, never to be funded.

2,205 bytes, 10 gates that ask [58, 58, 59, 59, 59, 59, 59, 59, 59, 59] bytes, 90 commitments, no clamp, each index next to
its gate's items, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser on these bytes (`decide +kernel`, no axiom). `sound` is `npool_bytes_chain` of
`NoClamp.lean` for them.
-/
import GateProof.NoClamp

namespace Gate

namespace ChainNoClamp64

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
    h "5e849c13c6ff3b7d0ddd49b1917e30152f592faf",
    h "7db0cc6ab0f4d2d0c77df7f1f397c5d2614fecef",
    h "fde55d46dd0f1357d3318c00cdde4d294adc78a1",
    h "bc71f11988b8216c99a1680adb5bb045a8f199c3",
    h "aec4dfc988476f4c407b9476b200fa3355fac026",
    h "4b2f4a6bacaad0d2f5738644850d14ec5792b1db",
    h "84c129b143513e929f8bf40556a672eb08200034",
    h "97c278f4278469acc1a9f0d5a9a2871f6d24f188",
    h "7586edf9081fd31cc003cc347754f52a51a45059",
    h "5ef6f8fdfdc43688bcd3b676ba35ac31a0af1ae2",
    h "73e43e00337767f1240b8bf80f1a8352284c5ecc",
    h "d324534705cce60cec790f6559a29a661538ebd8",
    h "291f3e5e65d535f281918274cd0d1b326cdd9443",
    h "a0e4f77cde34918b8a021047b002891418fc6010",
    h "6d98f6fb66b32f3bb43ff9e4b94794d9e2bc92ed",
    h "5d3d2ebbf694165d26d786fe1472104f273204cc",
    h "d7e6ea0355a16ebe95ef7f6ace3d981afb5444dd",
    h "f23bc87f258cbd7dd94fa8ef0d58e16a9f0912af",
    h "4b70acf65150208b7d545834a825765a1c050b17",
    h "d953fdffed938f6c57bc53daeb5ac34881483a9b",
    h "ef5142920cae4cb7eb5fb76b9e2106ee9ef0e597",
    h "8641d9ad797e8cc8e0d8fe9fbc7ffad1386d8953",
    h "f08f80b9b12a91196622d7261068f4805870f752",
    h "4b4b81df56174000115d858a6b0e8b80da271984",
    h "8fc1458da83fd1ca0385a9b95454b8f76b5f958f",
    h "4e8e3ae648db7e1918ad49b57c60273a075f8361",
    h "f6652fb7abccfb0839684cc88db0b53fad3be89f",
    h "b1dfa0f98ef359e72cf6ed3238cd462ccc760b25",
    h "a7a012d98cb43482102ede1432f1afc5fd0a15b9",
    h "cc38780113adfaf0c848a94254a72ac829562845",
    h "2467e013efe8ff6f65f0f819fa7c69c04f8576a6",
    h "f1ec0162ee6881f735c7584e18963664f25abab1",
    h "d97bceacef3b310ee1b65ce9b37fa4a55df848e4",
    h "1c79e19821dc957e9630eef39af5f1fe07f8acd5",
    h "abe0b125da631d60c18649ef1d4ae44b8bd63121",
    h "98ea80688ffb67ca7d4596089f6d1e2403a4dd57",
    h "c1048e740647cbfb82427a9de2c655b3653a6bd5",
    h "cb0130bd96e141aaf560f8b1e8162e711908df71",
    h "8f3ac23aea6805f61d2937560e8178c1539a1f0d",
    h "8d74ad4e5e81e9b3f128c78f5c3ee60019617a62",
    h "bf1a81fc85d7512468a2f7d3767f3c2aa7d77560",
    h "3ec52772de5630398ca767730eae3f8d7536cbc9",
    h "d466e17e2b2c64be60344cd34fe6e211c5555881",
    h "f1b31c27d2ebd268e06481e278c21150de3b5da0",
    h "ee18961f9cde4367c31e16fd13e7f94bdc641dc0",
    h "651b72912a38de96e2585e82fb3337d29e675d6e",
    h "89b64c01d1114c408b891f5eb62f74d61550233d",
    h "29e2fe637a84cb5f831809a6cb812b31855368ad",
    h "265a1db10f24bc92d6aa68ebab3bf3bc17c45d87",
    h "a824879e9082194c096e931fe2987cf2fa098906",
    h "5279bc8f403a7556c50a525788220c4d67985e48",
    h "fb152bb3a048c1f89e095c9083353e78b9fb494c",
    h "9e6d5784825e6bb3c07495f0dd1651be38e49734",
    h "0cf36260f0fe98ff670a22c4bd41abcf779eb0e6",
    h "5b60d1e8d069b43443c0baca946f3b94d01cf9ac",
    h "144ecdc905023e726b1e7c07a3ae34bfb5552faa",
    h "8fd9c88e313bf43ff4fd5181a5257ab4390b64bc",
    h "3c64abeafdc24b06ba7a29d344741a2459fb4c5b",
    h "ec4513f901669305b13d0df86636574d21cfb012",
    h "fe124412c501513adc18833798b807cb88c0c8b5",
    h "ab755e797ff1a1683bbcd2defd7a072b76e74061",
    h "51d918eae09bdd9e8a7e389d510c40ea0f325b78",
    h "ddc4a16e2cafff1b41d0901e2881e409c7db3c60",
    h "a58a00c05a7e5da8730e27758d08eba254a16d3a",
    h "37b3baa88d9202280c7723edc8a04d51d1ac70eb",
    h "b62bf9874bfd116f1fc40ae563dc6ce13dd01982",
    h "48cfc4287852e2999fdc02c9eb130429c91f1a49",
    h "b2cac7d6aa29f984d5b78822f69f165feef0b34e",
    h "40b9e9a687561c5bd54f453850518f385bf195d2",
    h "dbc773ad4e04c6a9ae7b413adce9fdcb0e83f35e",
    h "101154d3eb564ef2cba09690eccebde8235a6de2",
    h "6d32b020b30de8c0e0fc64bd772694947ec149a2",
    h "c0a32dea07572e361a6c58ad11e028925b28214f",
    h "e2911fb8855e61ce8c1dc418b14a26da301785c4",
    h "378270a714d091bd1f878f29af53414a7249d24c",
    h "d6d8263122fcf2d1265fc2a0b7bdfb9563dd1e2d",
    h "8c14dd38615ce4dd7283fd19ead494cad82af1e3",
    h "532bf7474d2ab171bc8982be3007bb3734c7d973",
    h "d2c433f6c549082fc49b080432665a98167792e4",
    h "43e8ed72ef018e697087a49bc569f1a16b37acc2",
    h "5613e0375f9dd1c2bf43da92a6ef37a9e340b454",
    h "5be9a6b080fc2c8c1ce209af0710706cf3bdaa27",
    h "1bc05a21f47d1d7af15c139dba83d57eb40fe673",
    h "bd8c84c7710dba81e72d37d3b2243b4cc2dcd05f",
    h "910e07b088f7a67da8c146fb87abea65a4bf63a1",
    h "43c2312d2b3867c094ce7394b361e8376141d9cb",
    h "ab27e9dbf5cf8c5855952653f1ca0ad59b5328f0",
    h "37776aec70e595d9960a835f5c5c2bfe81439a00",
    h "289808852eb3743bcfaa73913610e5ee3dce480f",
    h "07afc50f3961d7551e9fd7e5558e58282da849d0"]
  gates := [⟨false, 58⟩, ⟨false, 58⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "024f8f2fc34e12a1ceba2ff76e41a31abac3229db6e166f959eed867e30a6b3dd5"

/-- The bytes of the script. -/
def script : Bytes := h "145e849c13c6ff3b7d0ddd49b1917e30152f592faf147db0cc6ab0f4d2d0c77df7f1f397c5d2614fecef14fde55d46dd0f1357d3318c00cdde4d294adc78a114bc71f11988b8216c99a1680adb5bb045a8f199c314aec4dfc988476f4c407b9476b200fa3355fac026144b2f4a6bacaad0d2f5738644850d14ec5792b1db1484c129b143513e929f8bf40556a672eb082000341497c278f4278469acc1a9f0d5a9a2871f6d24f188147586edf9081fd31cc003cc347754f52a51a45059145ef6f8fdfdc43688bcd3b676ba35ac31a0af1ae21473e43e00337767f1240b8bf80f1a8352284c5ecc14d324534705cce60cec790f6559a29a661538ebd814291f3e5e65d535f281918274cd0d1b326cdd944314a0e4f77cde34918b8a021047b002891418fc6010146d98f6fb66b32f3bb43ff9e4b94794d9e2bc92ed145d3d2ebbf694165d26d786fe1472104f273204cc14d7e6ea0355a16ebe95ef7f6ace3d981afb5444dd14f23bc87f258cbd7dd94fa8ef0d58e16a9f0912af144b70acf65150208b7d545834a825765a1c050b1714d953fdffed938f6c57bc53daeb5ac34881483a9b14ef5142920cae4cb7eb5fb76b9e2106ee9ef0e597148641d9ad797e8cc8e0d8fe9fbc7ffad1386d895314f08f80b9b12a91196622d7261068f4805870f752144b4b81df56174000115d858a6b0e8b80da271984148fc1458da83fd1ca0385a9b95454b8f76b5f958f144e8e3ae648db7e1918ad49b57c60273a075f836114f6652fb7abccfb0839684cc88db0b53fad3be89f14b1dfa0f98ef359e72cf6ed3238cd462ccc760b2514a7a012d98cb43482102ede1432f1afc5fd0a15b914cc38780113adfaf0c848a94254a72ac829562845142467e013efe8ff6f65f0f819fa7c69c04f8576a614f1ec0162ee6881f735c7584e18963664f25abab114d97bceacef3b310ee1b65ce9b37fa4a55df848e4141c79e19821dc957e9630eef39af5f1fe07f8acd514abe0b125da631d60c18649ef1d4ae44b8bd631211498ea80688ffb67ca7d4596089f6d1e2403a4dd5714c1048e740647cbfb82427a9de2c655b3653a6bd514cb0130bd96e141aaf560f8b1e8162e711908df71148f3ac23aea6805f61d2937560e8178c1539a1f0d148d74ad4e5e81e9b3f128c78f5c3ee60019617a6214bf1a81fc85d7512468a2f7d3767f3c2aa7d77560143ec52772de5630398ca767730eae3f8d7536cbc914d466e17e2b2c64be60344cd34fe6e211c555588114f1b31c27d2ebd268e06481e278c21150de3b5da014ee18961f9cde4367c31e16fd13e7f94bdc641dc014651b72912a38de96e2585e82fb3337d29e675d6e1489b64c01d1114c408b891f5eb62f74d61550233d1429e2fe637a84cb5f831809a6cb812b31855368ad14265a1db10f24bc92d6aa68ebab3bf3bc17c45d8714a824879e9082194c096e931fe2987cf2fa098906145279bc8f403a7556c50a525788220c4d67985e4814fb152bb3a048c1f89e095c9083353e78b9fb494c149e6d5784825e6bb3c07495f0dd1651be38e49734140cf36260f0fe98ff670a22c4bd41abcf779eb0e6145b60d1e8d069b43443c0baca946f3b94d01cf9ac14144ecdc905023e726b1e7c07a3ae34bfb5552faa148fd9c88e313bf43ff4fd5181a5257ab4390b64bc143c64abeafdc24b06ba7a29d344741a2459fb4c5b14ec4513f901669305b13d0df86636574d21cfb01214fe124412c501513adc18833798b807cb88c0c8b514ab755e797ff1a1683bbcd2defd7a072b76e740611451d918eae09bdd9e8a7e389d510c40ea0f325b7814ddc4a16e2cafff1b41d0901e2881e409c7db3c6014a58a00c05a7e5da8730e27758d08eba254a16d3a1437b3baa88d9202280c7723edc8a04d51d1ac70eb14b62bf9874bfd116f1fc40ae563dc6ce13dd019821448cfc4287852e2999fdc02c9eb130429c91f1a4914b2cac7d6aa29f984d5b78822f69f165feef0b34e1440b9e9a687561c5bd54f453850518f385bf195d214dbc773ad4e04c6a9ae7b413adce9fdcb0e83f35e14101154d3eb564ef2cba09690eccebde8235a6de2146d32b020b30de8c0e0fc64bd772694947ec149a214c0a32dea07572e361a6c58ad11e028925b28214f14e2911fb8855e61ce8c1dc418b14a26da301785c414378270a714d091bd1f878f29af53414a7249d24c14d6d8263122fcf2d1265fc2a0b7bdfb9563dd1e2d148c14dd38615ce4dd7283fd19ead494cad82af1e314532bf7474d2ab171bc8982be3007bb3734c7d97314d2c433f6c549082fc49b080432665a98167792e41443e8ed72ef018e697087a49bc569f1a16b37acc2145613e0375f9dd1c2bf43da92a6ef37a9e340b454145be9a6b080fc2c8c1ce209af0710706cf3bdaa27141bc05a21f47d1d7af15c139dba83d57eb40fe67314bd8c84c7710dba81e72d37d3b2243b4cc2dcd05f14910e07b088f7a67da8c146fb87abea65a4bf63a11443c2312d2b3867c094ce7394b361e8376141d9cb14ab27e9dbf5cf8c5855952653f1ca0ad59b5328f01437776aec70e595d9960a835f5c5c2bfe81439a0014289808852eb3743bcfaa73913610e5ee3dce480f1407afc50f3961d7551e9fd7e5558e58282da849d0015a7a7a015b79a988015d7a7a015e79a98801607a7a016179a98801637a7a016479a98801667a7a016779a98801697a7a016a79a988016c7a7a016d79a988016f7a7a017079a98801727a7a017379a98801757a7a017679a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad537982013a8878adabadad785379ad537982013a8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21024f8f2fc34e12a1ceba2ff76e41a31abac3229db6e166f959eed867e30a6b3dd5ac"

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

end ChainNoClamp64

end Gate
