/-
PinLevel95: the P2WSH lock with pins, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 95 of the PQSB repository, `PinLock.generate((55, 58, 59, 59, 59, 59, 59, 59), 88, 6)` of
`qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit 36660a8; it is not in `LEVELS`. Built by
`script_of(coms, pub, limits, k)` from the public test label 'p2wsh pins check'. Its
secrets follow from that label: a test lock, never to be funded.

2,176 bytes, 8 gates that ask [55, 58, 59, 59, 59, 59, 59, 59] bytes, 88 commitments, pins at the first 6
positions, no clamp, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser of `PinsBytes.lean` on these bytes (`decide +kernel`, no axiom). `sound` is
`pin_bytes_chain` for them.
-/
import GateProof.PinsBytes

namespace Gate

namespace PinLevel95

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
    h "634e21ce924525db1a2d1309063b402c084a71b8",
    h "cc068703567268fdd4fd88969027c189a4ee8576",
    h "a81a993c7be6614544b85249717d82dd49063bfe",
    h "05987b51ef206f30f29b4417dd235917ec9733d2",
    h "927a53e8e81f49d2de4d04b2eeb34e179fe138de",
    h "179530daa13e67fb6c79bcf3e849ff8b2a417159",
    h "96007aa8c9bd8b0a8aafc81671ac4e230bbdbbb2",
    h "6e7eedd4abc1debb172e4a771195682d96b4cb96",
    h "35e28b84ed5e1378b73adcbc0393894dae806758",
    h "6ea9740d9469243a6f27a061c89e37772b5efc00",
    h "9054eaaba46d61e0b3e904a1722cb56fcfb0659f",
    h "d6b1c89d348ad0b1cbf4dc8423b6613b99dbcfec",
    h "c7a16d840d6ec243b6afdb39baf7ab4c92f117b0",
    h "2a8cd97953949e25225b60193a746d928131c73c",
    h "e3022a3e02b46a311e52d5d355306553407b6fb0",
    h "ceab2dd476eaf57f583e497db957751d842b04d6",
    h "28a82457e19cb08970ebf5927b8d7bb0034c318c",
    h "e7aa214a6dd57c7abf3f30afa766019083b2aa8e",
    h "520a6702ac327228c540f018e631dbbe71aefedc",
    h "b1a03d0cf0ced699e0e07f21a5cd64d9e372befe",
    h "aa55961ad0e1023f69bd935b646d1a4c80da7ec5",
    h "a54da9a5636055efb9bdd0e5115c1282c336cabf",
    h "ad93299f78169bb5962fc9a3fbf0b34527f9ef59",
    h "2a1e31b27d1d275b51f5b8b3b5e0ebd5125ad1a6",
    h "93dc47ff4afe161009ed336920aa4c4a89f5b3f8",
    h "76da079d6beaa75a5b4714146969d9be215219ef",
    h "14b9fa6a698474d016f030182b54846c9a7c1acc",
    h "63114900dd37dc5aac911aecb7eda27aedd78852",
    h "ee2ede99f46e79bddad4be4060189c020331269f",
    h "58b3bb03caf0fe16890bcb3903e17438178af4c5",
    h "92409fdfc85ddf98bce9b4eaff3bc9d76094dac6",
    h "9c14ca9061f8416c0de8c0e9e086b7b46a41be89",
    h "09924813217ae6705c12a897886ccbb1bc249db4",
    h "b9d11f3abf91cf5bf53e8c4fa890b8c112a5f9c0",
    h "9e1188f6d7a5a37a38db9641a7b434d3e32f58d4",
    h "57ebb31a21870b77ddc7ba37791c1ed83eec4ba7",
    h "e2380eb24b8a00ea910fe77ee736d732b2404f28",
    h "ec4bce75a00beb357b8c89e6deaf49aa15d5f580",
    h "106d0f34a413d654a7880588b3a9271419dfab9d",
    h "a8dbec45db508242d63ef19d4a00340597566a66",
    h "8a510c24590de6921337aa8894f3ae041312b9ad",
    h "54ddfb02416128f137f4c73bd2e395dbaf14a2c0",
    h "d03741eabd834ee08da8bb9deed4fde4bf33bd5e",
    h "8b4c09bb99eae36356f16032bf6a74ffcaa542af",
    h "5e1e0557577cadd2e803ddd171d59de38d6bb2bf",
    h "f81ed88b96f7c029efe353b8a08f980e71cf37b9",
    h "96cc3fce6239d43d94420ac9ad2c3326fee61887",
    h "256c1ca905ed2a6cf1d1068c80f0af01ed4a0e05",
    h "44ff970c69688adb72bfc47d23a440cff4341a33",
    h "976e9dbf18c7d0b54aed968082d7e5220c6528b6",
    h "f4de86eddfb1b2ae258317d83444ccc1ace46b50",
    h "0f1c1691f30363a632f15da75acf57a89d060845",
    h "12bfaa5d53b59f8e651035820246ae6a02c755f0",
    h "c6ad0025aaeca7b3a9af1968fd99f4b8812c1dd6",
    h "5576f54d5acfbd5a5759bb1bf50cb82b80aef611",
    h "dd3fa0e8f7de5a03392071781761afcd75ece598",
    h "966b4388d57cda8ad15d53ba4639a9cfda70d743",
    h "e6782be626b4554e808e4914784e5b2aa87ea6b9",
    h "47206fc1fe1f05c5fc1e91baa0838b3eb6bb7de8",
    h "1169861740a224d24b52910ab7de8e8d415c5ccc",
    h "0ce8de9ca2892c0264349f086c03fdfd1963a346",
    h "b81bacd68da5bf21291e176bb5493e24764c7c3b",
    h "74bab77a9771bafc7d6a955185989d552fbcf8ba",
    h "7bf1183edc75dc13a13307c7dce4dac2e69757c0",
    h "f0bf9acadb20a0319d906c4583472ca1640607bc",
    h "5fced7d8b2869745a97c41ae07753e156c630285",
    h "bcb991866bb365249362fe68128fa8a31ae88c30",
    h "e8f4cf852c5de80768e28b15606993b9da6b9d5a",
    h "52fa3136165c7042c849b2e0926223b1c404eadf",
    h "98830ea8cbce02598eca7529c5d0e3dfae8da485",
    h "036bef8d83737145d04d0045164b19903a2722fe",
    h "f205007c6e71ec4155aff574688f5dc289316452",
    h "188d59b6a9ee64d18eed13027c419cb5da6a5c05",
    h "4fc36a948fb6dbd5d1774c42c504b8bcf3d834f9",
    h "eaaaeaeeb8d39b4aa2cd89b460efe985099c6499",
    h "792487902152a354caed7cee6c2f14a688609616",
    h "5c7ada95648b57a14aacab0e81442e34116ecebe",
    h "772511463d2d2d1140c8df40e67cfdaa36a24402",
    h "e6fc5d2dc3076e93006a7e735d49b023dff88390",
    h "4ce6c351fe7276dd740de0086095a25498117a25",
    h "3189c3e41e25f8e049e0832d06f52a0ee7385054",
    h "adc81ca2173fd078d1e985f120c86466e75999cb",
    h "da4072fe54143db295cd61eba6932e427a770049",
    h "d7e7a27653ed4cdae46a7b2e53af88c45d151f66",
    h "a4df28bbef09a6e2bdbc7c18869c07d001785b84",
    h "c11ca53124f18bc600f03d46ce58c2cfa1cbad15",
    h "3e97a89117d96e197048b0a0a6071733517d2aa2",
    h "6c767b8cc359c6557090ea8ca5c86bd0a62e2179"]
  k := 6
  gates := [⟨false, 55⟩, ⟨false, 58⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "03f1fbd27aa65bc2f942810a1f7f9cc4ae6acba9824170678a83eb84d621318c45"

/-- The bytes of the script. -/
def script : Bytes := h "14634e21ce924525db1a2d1309063b402c084a71b814cc068703567268fdd4fd88969027c189a4ee857614a81a993c7be6614544b85249717d82dd49063bfe1405987b51ef206f30f29b4417dd235917ec9733d214927a53e8e81f49d2de4d04b2eeb34e179fe138de14179530daa13e67fb6c79bcf3e849ff8b2a4171591496007aa8c9bd8b0a8aafc81671ac4e230bbdbbb2146e7eedd4abc1debb172e4a771195682d96b4cb961435e28b84ed5e1378b73adcbc0393894dae806758146ea9740d9469243a6f27a061c89e37772b5efc00149054eaaba46d61e0b3e904a1722cb56fcfb0659f14d6b1c89d348ad0b1cbf4dc8423b6613b99dbcfec14c7a16d840d6ec243b6afdb39baf7ab4c92f117b0142a8cd97953949e25225b60193a746d928131c73c14e3022a3e02b46a311e52d5d355306553407b6fb014ceab2dd476eaf57f583e497db957751d842b04d61428a82457e19cb08970ebf5927b8d7bb0034c318c14e7aa214a6dd57c7abf3f30afa766019083b2aa8e14520a6702ac327228c540f018e631dbbe71aefedc14b1a03d0cf0ced699e0e07f21a5cd64d9e372befe14aa55961ad0e1023f69bd935b646d1a4c80da7ec514a54da9a5636055efb9bdd0e5115c1282c336cabf14ad93299f78169bb5962fc9a3fbf0b34527f9ef59142a1e31b27d1d275b51f5b8b3b5e0ebd5125ad1a61493dc47ff4afe161009ed336920aa4c4a89f5b3f81476da079d6beaa75a5b4714146969d9be215219ef1414b9fa6a698474d016f030182b54846c9a7c1acc1463114900dd37dc5aac911aecb7eda27aedd7885214ee2ede99f46e79bddad4be4060189c020331269f1458b3bb03caf0fe16890bcb3903e17438178af4c51492409fdfc85ddf98bce9b4eaff3bc9d76094dac6149c14ca9061f8416c0de8c0e9e086b7b46a41be891409924813217ae6705c12a897886ccbb1bc249db414b9d11f3abf91cf5bf53e8c4fa890b8c112a5f9c0149e1188f6d7a5a37a38db9641a7b434d3e32f58d41457ebb31a21870b77ddc7ba37791c1ed83eec4ba714e2380eb24b8a00ea910fe77ee736d732b2404f2814ec4bce75a00beb357b8c89e6deaf49aa15d5f58014106d0f34a413d654a7880588b3a9271419dfab9d14a8dbec45db508242d63ef19d4a00340597566a66148a510c24590de6921337aa8894f3ae041312b9ad1454ddfb02416128f137f4c73bd2e395dbaf14a2c014d03741eabd834ee08da8bb9deed4fde4bf33bd5e148b4c09bb99eae36356f16032bf6a74ffcaa542af145e1e0557577cadd2e803ddd171d59de38d6bb2bf14f81ed88b96f7c029efe353b8a08f980e71cf37b91496cc3fce6239d43d94420ac9ad2c3326fee6188714256c1ca905ed2a6cf1d1068c80f0af01ed4a0e051444ff970c69688adb72bfc47d23a440cff4341a3314976e9dbf18c7d0b54aed968082d7e5220c6528b614f4de86eddfb1b2ae258317d83444ccc1ace46b50140f1c1691f30363a632f15da75acf57a89d0608451412bfaa5d53b59f8e651035820246ae6a02c755f014c6ad0025aaeca7b3a9af1968fd99f4b8812c1dd6145576f54d5acfbd5a5759bb1bf50cb82b80aef61114dd3fa0e8f7de5a03392071781761afcd75ece59814966b4388d57cda8ad15d53ba4639a9cfda70d74314e6782be626b4554e808e4914784e5b2aa87ea6b91447206fc1fe1f05c5fc1e91baa0838b3eb6bb7de8141169861740a224d24b52910ab7de8e8d415c5ccc140ce8de9ca2892c0264349f086c03fdfd1963a34614b81bacd68da5bf21291e176bb5493e24764c7c3b1474bab77a9771bafc7d6a955185989d552fbcf8ba147bf1183edc75dc13a13307c7dce4dac2e69757c014f0bf9acadb20a0319d906c4583472ca1640607bc145fced7d8b2869745a97c41ae07753e156c63028514bcb991866bb365249362fe68128fa8a31ae88c3014e8f4cf852c5de80768e28b15606993b9da6b9d5a1452fa3136165c7042c849b2e0926223b1c404eadf1498830ea8cbce02598eca7529c5d0e3dfae8da48514036bef8d83737145d04d0045164b19903a2722fe14f205007c6e71ec4155aff574688f5dc28931645214188d59b6a9ee64d18eed13027c419cb5da6a5c05144fc36a948fb6dbd5d1774c42c504b8bcf3d834f914eaaaeaeeb8d39b4aa2cd89b460efe985099c649914792487902152a354caed7cee6c2f14a688609616145c7ada95648b57a14aacab0e81442e34116ecebe14772511463d2d2d1140c8df40e67cfdaa36a2440214e6fc5d2dc3076e93006a7e735d49b023dff88390144ce6c351fe7276dd740de0086095a25498117a25143189c3e41e25f8e049e0832d06f52a0ee738505414adc81ca2173fd078d1e985f120c86466e75999cb14da4072fe54143db295cd61eba6932e427a77004914d7e7a27653ed4cdae46a7b2e53af88c45d151f6614a4df28bbef09a6e2bdbc7c18869c07d001785b8414c11ca53124f18bc600f03d46ce58c2cfa1cbad15143e97a89117d96e197048b0a0a6071733517d2aa2146c767b8cc359c6557090ea8ca5c86bd0a62e21790158797a015a79a98801577a7a015b7aa688015a797a015c79a98801597a51937a015d7aa688015c797a015e79a988015b7a52937a015f7aa688015e797a016079a988015d7a53937a01617aa6880160797a016279a988015f7a54937a01637aa6880162797a016479a98801617a55937a01657aa68801647a7a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201378878adabadad785379ad537982013a8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad2103f1fbd27aa65bc2f942810a1f7f9cc4ae6acba9824170678a83eb84d621318c45ac"

/-- The model writes these bytes. -/
theorem bytes_eq : lock.bytes = script := by decide +kernel

/-- The parser reads these bytes as the model's script. -/
theorem parse_eq : pparse script = some (lock.prefixOps.map POp.norm, lock.rest.norm) := by
  decide +kernel

theorem valid : lock.Valid := by unfold PinLock.Valid; decide +kernel

/-- Every commitment has 20 bytes: contract 4 makes it no number and contract 5 no key. -/
theorem len20 : ∀ c ∈ lock.pool, c.length = 20 := by decide +kernel

theorem chain : ∀ g ∈ lock.gates, g.first = false := by decide +kernel

theorem shape : lock.k = 6 ∧ lock.gates.length = 8 ∧ lock.pool.length = 88 := by
  decide +kernel

/-- **Every witness that these bytes accept,** for every environment under contract 3's companion
and contracts 4 and 5, every function `rip` for `OP_RIPEMD160`, and the first three contracts as
every statement about a script: for each position an index, the gate's items and, at the first 6,
a tag, and a last item; the indexes run `pinRun` on the 88 commitments in the order of the
stack, each position taking the hash of its opening and each pinned one the `rip` of its tag; these
14 entries with some rest are a rearrangement of the pool; every gate's four checks hold and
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

end PinLevel95

end Gate
