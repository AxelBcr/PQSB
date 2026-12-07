/-
PinLevel87: the P2WSH lock with pins, given as its bytes. Written by `gate-proof/check/chain_instance.py`
from the bytes alone; do not edit by hand.

Level 87 of `qsb2/p2wsh_pins.py`, branch `pqai-btc-pins` at commit 36660a8, built by
`script_of(coms, pub, limits, k)` from the public test label 'p2wsh pins check'. Its
secrets follow from that label: a test lock, never to be funded.

2,176 bytes, 8 gates that ask [55, 59, 59, 59, 59, 59, 59, 59] bytes, 88 commitments, pins at the first 6
positions, no clamp, no separator between gates (the chain).

`bytes_eq` and `parse_eq` are checked by Lean's kernel, which runs the model's script and the
parser of `PinsBytes.lean` on these bytes (`decide +kernel`, no axiom). `sound` is
`pin_bytes_chain` for them.
-/
import GateProof.PinsBytes

namespace Gate

namespace PinLevel87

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
    h "6a7573a7d2220d808c96a6bf34cace2d22f2a987",
    h "d3d17f8574a3f01c1e912e94c5e73c9cf3f1ad85",
    h "67702fc4250b14692b56733ecab4f02b0928bb6e",
    h "16d4f8fb20219513809d366764a811819aab3053",
    h "bf9b61f5fd634ed715899a1b4e89a54def80e1ab",
    h "af6e0bc25ab45a8f9b37fb0b0fc5af6f44cdc9e6",
    h "1a18f11707d600ca60202ee5e55cfcf938a4b2a4",
    h "33f4afbf5d0a39dcee80fcbccdcec640b0b5fab5",
    h "09d11f3773ed0d53ebc947ba357e1be29bccc123",
    h "ad08fe510876d4c6ee722e8bdef3baab43baed12",
    h "bc3ffb14873fc7fb5e6bf17a45dc7561c3c5e858",
    h "d5d30a1d711840ea28c92b58c2eed18687328616",
    h "7afd6b68c4806623b7e1e1a118dcc8b5f3dd0575",
    h "61e257fbe6ade6dc68e99cc81507d50b1cfd733d",
    h "332db1a66b7fd89a06d71a2c4672e9230b3e2b0a",
    h "76663bf92902ebac10c010ee9436015edf71b8df",
    h "2df0bbd52b8cfac324c85e6f1800ff696d59c4de",
    h "c3ad0a4ef9b3d2135f3c17766796c1c06cd98405",
    h "b1987aed8d7b771b7eec9a2b3465fbaf52360fd8",
    h "633b33f106b5246fb240c0b9831586af93b9cba8",
    h "4fa5e2dfdf9ee92f02f84689152b23f50b676963",
    h "9bbd118afca323e3fd26336c6e43b85d9fd6bc7d",
    h "9d73af570aa7ab7dd6ee58eed60fa8ab9616ed22",
    h "0718121ae4935208f3404104b854bde3766d3328",
    h "297dee07c2d01ef8aaa519676b15ae3d0abfaeb3",
    h "4dbef702b6eadbf7bdca4344f97194561c7d69e2",
    h "aa25195bce024a60d9ec3d3c533fd7bfeed22e93",
    h "a6120954039ee673ffe0a9902f32293ea528ec48",
    h "93a9f387b02cc57d909bbd9117e2643780780fd6",
    h "cfc707581582a8b904e987f616fc9638adf3befe",
    h "3164d7577c0dd6c3e4fa3617fa675349da13bd46",
    h "36a31df587e08f978cd4175d303ceeb42b8b4679",
    h "7a492eab5e18691513a127d0abf6fa4433713580",
    h "23521e3bb04931f7f1764e9f37a25a1ab4f3f8c0",
    h "7837f91c2af2144bf0ad79e03a54614c21ed0229",
    h "aadb15b13f3a22331854cadbf1f77851cdb235bf",
    h "c291408f67e3300da92c7400c6a7b983075d70d4",
    h "afed39bac810019ab3de5a6befbff63cd85d21cd",
    h "e21aaadf25f0fc80ca73011e93d6a5a5fe70a372",
    h "f581ce46e2a303947477e30ecf2c61fbca3e8e0c",
    h "787c81b9ee5009b079e07275b8c211000fb5ef38",
    h "a6d9be471a4e421015ab795e11631a8d09f52e42",
    h "cd2c32f93e22057ca83a3a4c42ccc440bade8636",
    h "95d1026ccb3d247e00c6c46489db3e148c86d85a",
    h "c82287a57e1a693c2f4074ac17b097368a5b210c",
    h "91cdef55b9b9ef3a870a67b2ed5d611bda1693c4",
    h "5be9aecc2c3ed73a1459fa4dd860f7a9034d933e",
    h "c38132f704a95a842b208cde98917c32700821fc",
    h "deb15bd102863cb284b6fb07af75c938f69dac6a",
    h "eb132fbe48dbc4c7cf80eb868066f38d467117f1",
    h "9aff44947d9745e2323aa8b97bf133326d0b263e",
    h "27bd2b4e73b108fc14b096bc6a280abb7d4f4760",
    h "a72e71aaf199cc4eea3084cd0f22b91d9621fe81",
    h "43ddfe383fb229debf34bcd1ebd95f45251afa9e",
    h "7eda7af51b548ba5329bd40738dc46059d6b8956",
    h "218e3a34407edb7a1a9c010b5fbca3fcb5c3e3b6",
    h "ea4bc99223c812ad3f696f1e0539b773664d1f17",
    h "d264cc8bbc6aa6189e7ae8be4a13334c666c1096",
    h "aabe1fedc89a5e3f45c115b2082f8c9c7d910e10",
    h "40f8efab373ec85babc442066e99280d152b5f84",
    h "10e75cb296e3d9b8bc5ae6b3342f3c301523dc5b",
    h "4b707b53936f19395781c74be0983e9aeae3cace",
    h "4590c30656913dc708723a754467619257269a25",
    h "338af7b58edcb3d46f9b449f73223ceec341e658",
    h "5ee927208dd936fa898ca22fec2a8b1a611e5061",
    h "190188cca13a6135870b16569967e62e54e9b9f7",
    h "6150a97fb672019633aa0eaa7e042431b7da2fd6",
    h "dac71d646397afe1bfe179457632257774fab381",
    h "0c3da76ff98a1bb93589f238621bb0742a61f88e",
    h "839d0eae943be8519f7d52340f07bc51ab812e19",
    h "0b0a38565d0607d8add5f1fef04cb7d7d7c084c2",
    h "20251275443a87bccef7cb9d0730a81e886dcacf",
    h "c557ba2a91ba963723a0c47edc38fced59d92593",
    h "6ce4d61f38f0c4185f2e2d8cee5cac9d72767c8b",
    h "1899c93d18bd0822bd45c6caa26f14111a19c248",
    h "e5e94a0000e9637cc9104d6b371979da9c7ffc98",
    h "7b74a7f218a3ed3cfed72f2777a6189cb74416a3",
    h "485b0f80f2c5de543211df8900ab479210a670df",
    h "3bf5c66b54050c0c9bc911d8d4600fc83aac46ba",
    h "d6b0bba30617fb0120751b750d891d6c1fced653",
    h "eac1a5b8488b26cdba8dbdf0ec5c05dca17a7994",
    h "fb7f09d5f62f18db7b2675a94bba6e198529b7fe",
    h "4455c02baf0a968282a113f6f018a4834b6267d1",
    h "581019dfdf7e57edf58c40a21e3a5ecea6f63ca3",
    h "e9126ba0514a4d6a7948f9b7ea26fb50b4d2d269",
    h "1cf452d958ceaef12371d7f6eb65e023550a8a39",
    h "f04a6852227f41d35563c1e1b66f9af25c394c9a",
    h "045c1d9939bd16b11567b8f026fa3b965b16d85a"]
  k := 6
  gates := [⟨false, 55⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩, ⟨false, 59⟩]
  fresh := h "021f1f3efa4b8980c6b54f15bb1bea3f38769de4462369bad46cd2e98dc48b715f"

/-- The bytes of the script. -/
def script : Bytes := h "146a7573a7d2220d808c96a6bf34cace2d22f2a98714d3d17f8574a3f01c1e912e94c5e73c9cf3f1ad851467702fc4250b14692b56733ecab4f02b0928bb6e1416d4f8fb20219513809d366764a811819aab305314bf9b61f5fd634ed715899a1b4e89a54def80e1ab14af6e0bc25ab45a8f9b37fb0b0fc5af6f44cdc9e6141a18f11707d600ca60202ee5e55cfcf938a4b2a41433f4afbf5d0a39dcee80fcbccdcec640b0b5fab51409d11f3773ed0d53ebc947ba357e1be29bccc12314ad08fe510876d4c6ee722e8bdef3baab43baed1214bc3ffb14873fc7fb5e6bf17a45dc7561c3c5e85814d5d30a1d711840ea28c92b58c2eed18687328616147afd6b68c4806623b7e1e1a118dcc8b5f3dd05751461e257fbe6ade6dc68e99cc81507d50b1cfd733d14332db1a66b7fd89a06d71a2c4672e9230b3e2b0a1476663bf92902ebac10c010ee9436015edf71b8df142df0bbd52b8cfac324c85e6f1800ff696d59c4de14c3ad0a4ef9b3d2135f3c17766796c1c06cd9840514b1987aed8d7b771b7eec9a2b3465fbaf52360fd814633b33f106b5246fb240c0b9831586af93b9cba8144fa5e2dfdf9ee92f02f84689152b23f50b676963149bbd118afca323e3fd26336c6e43b85d9fd6bc7d149d73af570aa7ab7dd6ee58eed60fa8ab9616ed22140718121ae4935208f3404104b854bde3766d332814297dee07c2d01ef8aaa519676b15ae3d0abfaeb3144dbef702b6eadbf7bdca4344f97194561c7d69e214aa25195bce024a60d9ec3d3c533fd7bfeed22e9314a6120954039ee673ffe0a9902f32293ea528ec481493a9f387b02cc57d909bbd9117e2643780780fd614cfc707581582a8b904e987f616fc9638adf3befe143164d7577c0dd6c3e4fa3617fa675349da13bd461436a31df587e08f978cd4175d303ceeb42b8b4679147a492eab5e18691513a127d0abf6fa44337135801423521e3bb04931f7f1764e9f37a25a1ab4f3f8c0147837f91c2af2144bf0ad79e03a54614c21ed022914aadb15b13f3a22331854cadbf1f77851cdb235bf14c291408f67e3300da92c7400c6a7b983075d70d414afed39bac810019ab3de5a6befbff63cd85d21cd14e21aaadf25f0fc80ca73011e93d6a5a5fe70a37214f581ce46e2a303947477e30ecf2c61fbca3e8e0c14787c81b9ee5009b079e07275b8c211000fb5ef3814a6d9be471a4e421015ab795e11631a8d09f52e4214cd2c32f93e22057ca83a3a4c42ccc440bade86361495d1026ccb3d247e00c6c46489db3e148c86d85a14c82287a57e1a693c2f4074ac17b097368a5b210c1491cdef55b9b9ef3a870a67b2ed5d611bda1693c4145be9aecc2c3ed73a1459fa4dd860f7a9034d933e14c38132f704a95a842b208cde98917c32700821fc14deb15bd102863cb284b6fb07af75c938f69dac6a14eb132fbe48dbc4c7cf80eb868066f38d467117f1149aff44947d9745e2323aa8b97bf133326d0b263e1427bd2b4e73b108fc14b096bc6a280abb7d4f476014a72e71aaf199cc4eea3084cd0f22b91d9621fe811443ddfe383fb229debf34bcd1ebd95f45251afa9e147eda7af51b548ba5329bd40738dc46059d6b895614218e3a34407edb7a1a9c010b5fbca3fcb5c3e3b614ea4bc99223c812ad3f696f1e0539b773664d1f1714d264cc8bbc6aa6189e7ae8be4a13334c666c109614aabe1fedc89a5e3f45c115b2082f8c9c7d910e101440f8efab373ec85babc442066e99280d152b5f841410e75cb296e3d9b8bc5ae6b3342f3c301523dc5b144b707b53936f19395781c74be0983e9aeae3cace144590c30656913dc708723a754467619257269a2514338af7b58edcb3d46f9b449f73223ceec341e658145ee927208dd936fa898ca22fec2a8b1a611e506114190188cca13a6135870b16569967e62e54e9b9f7146150a97fb672019633aa0eaa7e042431b7da2fd614dac71d646397afe1bfe179457632257774fab381140c3da76ff98a1bb93589f238621bb0742a61f88e14839d0eae943be8519f7d52340f07bc51ab812e19140b0a38565d0607d8add5f1fef04cb7d7d7c084c21420251275443a87bccef7cb9d0730a81e886dcacf14c557ba2a91ba963723a0c47edc38fced59d92593146ce4d61f38f0c4185f2e2d8cee5cac9d72767c8b141899c93d18bd0822bd45c6caa26f14111a19c24814e5e94a0000e9637cc9104d6b371979da9c7ffc98147b74a7f218a3ed3cfed72f2777a6189cb74416a314485b0f80f2c5de543211df8900ab479210a670df143bf5c66b54050c0c9bc911d8d4600fc83aac46ba14d6b0bba30617fb0120751b750d891d6c1fced65314eac1a5b8488b26cdba8dbdf0ec5c05dca17a799414fb7f09d5f62f18db7b2675a94bba6e198529b7fe144455c02baf0a968282a113f6f018a4834b6267d114581019dfdf7e57edf58c40a21e3a5ecea6f63ca314e9126ba0514a4d6a7948f9b7ea26fb50b4d2d269141cf452d958ceaef12371d7f6eb65e023550a8a3914f04a6852227f41d35563c1e1b66f9af25c394c9a14045c1d9939bd16b11567b8f026fa3b965b16d85a0158797a015a79a98801577a7a015b7aa688015a797a015c79a98801597a51937a015d7aa688015c797a015e79a988015b7a52937a015f7aa688015e797a016079a988015d7a53937a01617aa6880160797a016279a988015f7a54937a01637aa6880162797a016479a98801617a55937a01657aa68801647a7a016579a98801677a7a016879a9886d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d785379ad53798201378878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad785379ad537982013b8878adabadad21021f1f3efa4b8980c6b54f15bb1bea3f38769de4462369bad46cd2e98dc48b715fac"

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

end PinLevel87

end Gate
